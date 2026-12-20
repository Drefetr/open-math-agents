import order67_lean.master.PrivPairCheck
import order67_lean.master.PrivPairData

/-! Graph constraints justifying clauses 8192 to 9849. -/
namespace Erdos151.Order67.Master.Priv.Pair.Data.Input4
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 8215 then (bif Nat.ble i 8203 then (bif Nat.ble i 8197 then (bif Nat.ble i 8194 then (bif Nat.ble i 8192 then .degree 6 5
 else (bif Nat.ble i 8193 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8195 then .degree 6 5
 else (bif Nat.ble i 8196 then .degree 6 5
 else .degree 6 5)))
 else (bif Nat.ble i 8200 then (bif Nat.ble i 8198 then .degree 6 5
 else (bif Nat.ble i 8199 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8201 then .degree 6 5
 else (bif Nat.ble i 8202 then .degree 6 5
 else .degree 6 5))))
 else (bif Nat.ble i 8209 then (bif Nat.ble i 8206 then (bif Nat.ble i 8204 then .degree 6 5
 else (bif Nat.ble i 8205 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8207 then .degree 6 5
 else (bif Nat.ble i 8208 then .degree 6 5
 else .degree 6 5)))
 else (bif Nat.ble i 8212 then (bif Nat.ble i 8210 then .degree 6 5
 else (bif Nat.ble i 8211 then .degree 6 5
 else .degree 6 5))
 else (bif Nat.ble i 8213 then .degree 6 5
 else (bif Nat.ble i 8214 then .orderD 6 7 false
 else .orderD 6 7 true)))))
 else (bif Nat.ble i 8227 then (bif Nat.ble i 8221 then (bif Nat.ble i 8218 then (bif Nat.ble i 8216 then .exclusive 6
 else (bif Nat.ble i 8217 then .double 6 0 false
 else .double 6 0 false))
 else (bif Nat.ble i 8219 then .double 6 0 false
 else (bif Nat.ble i 8220 then .double 6 0 false
 else .double 6 0 false)))
 else (bif Nat.ble i 8224 then (bif Nat.ble i 8222 then .double 6 0 false
 else (bif Nat.ble i 8223 then .double 6 0 true
 else .double 6 0 true))
 else (bif Nat.ble i 8225 then .double 6 0 true
 else (bif Nat.ble i 8226 then .double 6 0 true
 else .double 6 1 false))))
 else (bif Nat.ble i 8233 then (bif Nat.ble i 8230 then (bif Nat.ble i 8228 then .double 6 1 false
 else (bif Nat.ble i 8229 then .double 6 1 false
 else .double 6 1 false))
 else (bif Nat.ble i 8231 then .double 6 1 false
 else (bif Nat.ble i 8232 then .double 6 1 false
 else .double 6 1 true)))
 else (bif Nat.ble i 8236 then (bif Nat.ble i 8234 then .double 6 1 true
 else (bif Nat.ble i 8235 then .double 6 1 true
 else .double 6 2 false))
 else (bif Nat.ble i 8237 then .double 6 2 false
 else (bif Nat.ble i 8238 then .double 6 2 false
 else .double 6 2 false))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 8263 then (bif Nat.ble i 8251 then (bif Nat.ble i 8245 then (bif Nat.ble i 8242 then (bif Nat.ble i 8240 then .double 6 2 false
 else (bif Nat.ble i 8241 then .double 6 2 false
 else .double 6 2 true))
 else (bif Nat.ble i 8243 then .double 6 2 true
 else (bif Nat.ble i 8244 then .double 6 2 true
 else .double 6 2 true)))
 else (bif Nat.ble i 8248 then (bif Nat.ble i 8246 then .double 6 3 false
 else (bif Nat.ble i 8247 then .double 6 3 false
 else .double 6 3 false))
 else (bif Nat.ble i 8249 then .double 6 3 false
 else (bif Nat.ble i 8250 then .double 6 3 false
 else .room 6 1))))
 else (bif Nat.ble i 8257 then (bif Nat.ble i 8254 then (bif Nat.ble i 8252 then .room 6 1
 else (bif Nat.ble i 8253 then .room 6 1
 else .room 6 1))
 else (bif Nat.ble i 8255 then .room 6 1
 else (bif Nat.ble i 8256 then .room 6 2
 else .room 6 2)))
 else (bif Nat.ble i 8260 then (bif Nat.ble i 8258 then .room 6 2
 else (bif Nat.ble i 8259 then .degree 7 1
 else .degree 7 1))
 else (bif Nat.ble i 8261 then .degree 7 1
 else (bif Nat.ble i 8262 then .degree 7 1
 else .degree 7 1)))))
 else (bif Nat.ble i 8275 then (bif Nat.ble i 8269 then (bif Nat.ble i 8266 then (bif Nat.ble i 8264 then .degree 7 1
 else (bif Nat.ble i 8265 then .degree 7 1
 else .degree 7 2))
 else (bif Nat.ble i 8267 then .degree 7 3
 else (bif Nat.ble i 8268 then .degree 7 3
 else .degree 7 3)))
 else (bif Nat.ble i 8272 then (bif Nat.ble i 8270 then .degree 7 3
 else (bif Nat.ble i 8271 then .degree 7 3
 else .degree 7 3))
 else (bif Nat.ble i 8273 then .degree 7 3
 else (bif Nat.ble i 8274 then .degree 7 3
 else .degree 7 3))))
 else (bif Nat.ble i 8281 then (bif Nat.ble i 8278 then (bif Nat.ble i 8276 then .degree 7 3
 else (bif Nat.ble i 8277 then .degree 7 3
 else .degree 7 3))
 else (bif Nat.ble i 8279 then .degree 7 3
 else (bif Nat.ble i 8280 then .degree 7 3
 else .degree 7 3)))
 else (bif Nat.ble i 8284 then (bif Nat.ble i 8282 then .degree 7 3
 else (bif Nat.ble i 8283 then .degree 7 3
 else .degree 7 3))
 else (bif Nat.ble i 8285 then .degree 7 3
 else (bif Nat.ble i 8286 then .degree 7 3
 else .degree 7 4))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 8311 then (bif Nat.ble i 8299 then (bif Nat.ble i 8293 then (bif Nat.ble i 8290 then (bif Nat.ble i 8288 then .degree 7 4
 else (bif Nat.ble i 8289 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8291 then .degree 7 4
 else (bif Nat.ble i 8292 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8296 then (bif Nat.ble i 8294 then .degree 7 4
 else (bif Nat.ble i 8295 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8297 then .degree 7 4
 else (bif Nat.ble i 8298 then .degree 7 4
 else .degree 7 4))))
 else (bif Nat.ble i 8305 then (bif Nat.ble i 8302 then (bif Nat.ble i 8300 then .degree 7 4
 else (bif Nat.ble i 8301 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8303 then .degree 7 4
 else (bif Nat.ble i 8304 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8308 then (bif Nat.ble i 8306 then .degree 7 4
 else (bif Nat.ble i 8307 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8309 then .degree 7 4
 else (bif Nat.ble i 8310 then .degree 7 4
 else .degree 7 4)))))
 else (bif Nat.ble i 8323 then (bif Nat.ble i 8317 then (bif Nat.ble i 8314 then (bif Nat.ble i 8312 then .degree 7 4
 else (bif Nat.ble i 8313 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8315 then .degree 7 4
 else (bif Nat.ble i 8316 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8320 then (bif Nat.ble i 8318 then .degree 7 4
 else (bif Nat.ble i 8319 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8321 then .degree 7 4
 else (bif Nat.ble i 8322 then .degree 7 4
 else .degree 7 4))))
 else (bif Nat.ble i 8329 then (bif Nat.ble i 8326 then (bif Nat.ble i 8324 then .degree 7 4
 else (bif Nat.ble i 8325 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8327 then .degree 7 4
 else (bif Nat.ble i 8328 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8332 then (bif Nat.ble i 8330 then .degree 7 4
 else (bif Nat.ble i 8331 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8333 then .degree 7 4
 else (bif Nat.ble i 8334 then .degree 7 4
 else .degree 7 4))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 8359 then (bif Nat.ble i 8347 then (bif Nat.ble i 8341 then (bif Nat.ble i 8338 then (bif Nat.ble i 8336 then .degree 7 4
 else (bif Nat.ble i 8337 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8339 then .degree 7 4
 else (bif Nat.ble i 8340 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8344 then (bif Nat.ble i 8342 then .degree 7 4
 else (bif Nat.ble i 8343 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8345 then .degree 7 4
 else (bif Nat.ble i 8346 then .degree 7 4
 else .degree 7 4))))
 else (bif Nat.ble i 8353 then (bif Nat.ble i 8350 then (bif Nat.ble i 8348 then .degree 7 4
 else (bif Nat.ble i 8349 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8351 then .degree 7 4
 else (bif Nat.ble i 8352 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8356 then (bif Nat.ble i 8354 then .degree 7 4
 else (bif Nat.ble i 8355 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8357 then .degree 7 4
 else (bif Nat.ble i 8358 then .degree 7 4
 else .degree 7 4)))))
 else (bif Nat.ble i 8371 then (bif Nat.ble i 8365 then (bif Nat.ble i 8362 then (bif Nat.ble i 8360 then .degree 7 4
 else (bif Nat.ble i 8361 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8363 then .degree 7 4
 else (bif Nat.ble i 8364 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8368 then (bif Nat.ble i 8366 then .degree 7 4
 else (bif Nat.ble i 8367 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8369 then .degree 7 4
 else (bif Nat.ble i 8370 then .degree 7 4
 else .degree 7 4))))
 else (bif Nat.ble i 8377 then (bif Nat.ble i 8374 then (bif Nat.ble i 8372 then .degree 7 4
 else (bif Nat.ble i 8373 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8375 then .degree 7 4
 else (bif Nat.ble i 8376 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8380 then (bif Nat.ble i 8378 then .degree 7 4
 else (bif Nat.ble i 8379 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8381 then .degree 7 4
 else (bif Nat.ble i 8382 then .degree 7 4
 else .degree 7 4))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 8407 then (bif Nat.ble i 8395 then (bif Nat.ble i 8389 then (bif Nat.ble i 8386 then (bif Nat.ble i 8384 then .degree 7 4
 else (bif Nat.ble i 8385 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8387 then .degree 7 4
 else (bif Nat.ble i 8388 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8392 then (bif Nat.ble i 8390 then .degree 7 4
 else (bif Nat.ble i 8391 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8393 then .degree 7 4
 else (bif Nat.ble i 8394 then .degree 7 4
 else .degree 7 4))))
 else (bif Nat.ble i 8401 then (bif Nat.ble i 8398 then (bif Nat.ble i 8396 then .degree 7 4
 else (bif Nat.ble i 8397 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8399 then .degree 7 4
 else (bif Nat.ble i 8400 then .degree 7 4
 else .degree 7 4)))
 else (bif Nat.ble i 8404 then (bif Nat.ble i 8402 then .degree 7 4
 else (bif Nat.ble i 8403 then .degree 7 4
 else .degree 7 4))
 else (bif Nat.ble i 8405 then .degree 7 4
 else (bif Nat.ble i 8406 then .degree 7 5
 else .degree 7 5)))))
 else (bif Nat.ble i 8419 then (bif Nat.ble i 8413 then (bif Nat.ble i 8410 then (bif Nat.ble i 8408 then .degree 7 5
 else (bif Nat.ble i 8409 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8411 then .degree 7 5
 else (bif Nat.ble i 8412 then .degree 7 5
 else .degree 7 5)))
 else (bif Nat.ble i 8416 then (bif Nat.ble i 8414 then .degree 7 5
 else (bif Nat.ble i 8415 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8417 then .degree 7 5
 else (bif Nat.ble i 8418 then .degree 7 5
 else .degree 7 5))))
 else (bif Nat.ble i 8425 then (bif Nat.ble i 8422 then (bif Nat.ble i 8420 then .degree 7 5
 else (bif Nat.ble i 8421 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8423 then .degree 7 5
 else (bif Nat.ble i 8424 then .degree 7 5
 else .degree 7 5)))
 else (bif Nat.ble i 8428 then (bif Nat.ble i 8426 then .degree 7 5
 else (bif Nat.ble i 8427 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8429 then .degree 7 5
 else (bif Nat.ble i 8430 then .degree 7 5
 else .degree 7 5))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 8455 then (bif Nat.ble i 8443 then (bif Nat.ble i 8437 then (bif Nat.ble i 8434 then (bif Nat.ble i 8432 then .degree 7 5
 else (bif Nat.ble i 8433 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8435 then .degree 7 5
 else (bif Nat.ble i 8436 then .degree 7 5
 else .degree 7 5)))
 else (bif Nat.ble i 8440 then (bif Nat.ble i 8438 then .degree 7 5
 else (bif Nat.ble i 8439 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8441 then .degree 7 5
 else (bif Nat.ble i 8442 then .degree 7 5
 else .degree 7 5))))
 else (bif Nat.ble i 8449 then (bif Nat.ble i 8446 then (bif Nat.ble i 8444 then .degree 7 5
 else (bif Nat.ble i 8445 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8447 then .degree 7 5
 else (bif Nat.ble i 8448 then .degree 7 5
 else .degree 7 5)))
 else (bif Nat.ble i 8452 then (bif Nat.ble i 8450 then .degree 7 5
 else (bif Nat.ble i 8451 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8453 then .degree 7 5
 else (bif Nat.ble i 8454 then .degree 7 5
 else .degree 7 5)))))
 else (bif Nat.ble i 8467 then (bif Nat.ble i 8461 then (bif Nat.ble i 8458 then (bif Nat.ble i 8456 then .degree 7 5
 else (bif Nat.ble i 8457 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8459 then .degree 7 5
 else (bif Nat.ble i 8460 then .degree 7 5
 else .degree 7 5)))
 else (bif Nat.ble i 8464 then (bif Nat.ble i 8462 then .degree 7 5
 else (bif Nat.ble i 8463 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8465 then .degree 7 5
 else (bif Nat.ble i 8466 then .degree 7 5
 else .degree 7 5))))
 else (bif Nat.ble i 8473 then (bif Nat.ble i 8470 then (bif Nat.ble i 8468 then .degree 7 5
 else (bif Nat.ble i 8469 then .degree 7 5
 else .degree 7 5))
 else (bif Nat.ble i 8471 then .degree 7 5
 else (bif Nat.ble i 8472 then .orderD 7 8 false
 else .orderD 7 8 true)))
 else (bif Nat.ble i 8476 then (bif Nat.ble i 8474 then .double 7 0 false
 else (bif Nat.ble i 8475 then .double 7 0 false
 else .double 7 0 false))
 else (bif Nat.ble i 8477 then .double 7 0 false
 else (bif Nat.ble i 8478 then .double 7 0 false
 else .double 7 0 false))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 8503 then (bif Nat.ble i 8491 then (bif Nat.ble i 8485 then (bif Nat.ble i 8482 then (bif Nat.ble i 8480 then .double 7 0 true
 else (bif Nat.ble i 8481 then .double 7 0 true
 else .double 7 1 false))
 else (bif Nat.ble i 8483 then .double 7 1 false
 else (bif Nat.ble i 8484 then .double 7 1 false
 else .double 7 1 false)))
 else (bif Nat.ble i 8488 then (bif Nat.ble i 8486 then .double 7 1 false
 else (bif Nat.ble i 8487 then .double 7 1 false
 else .double 7 1 true))
 else (bif Nat.ble i 8489 then .double 7 1 true
 else (bif Nat.ble i 8490 then .double 7 1 true
 else .double 7 1 true))))
 else (bif Nat.ble i 8497 then (bif Nat.ble i 8494 then (bif Nat.ble i 8492 then .double 7 2 false
 else (bif Nat.ble i 8493 then .double 7 2 false
 else .double 7 2 false))
 else (bif Nat.ble i 8495 then .double 7 2 false
 else (bif Nat.ble i 8496 then .double 7 2 false
 else .double 7 2 false)))
 else (bif Nat.ble i 8500 then (bif Nat.ble i 8498 then .double 7 2 true
 else (bif Nat.ble i 8499 then .double 7 2 true
 else .double 7 3 false))
 else (bif Nat.ble i 8501 then .double 7 3 false
 else (bif Nat.ble i 8502 then .double 7 3 false
 else .double 7 3 true)))))
 else (bif Nat.ble i 8515 then (bif Nat.ble i 8509 then (bif Nat.ble i 8506 then (bif Nat.ble i 8504 then .double 7 3 true
 else (bif Nat.ble i 8505 then .room 7 1
 else .room 7 1))
 else (bif Nat.ble i 8507 then .room 7 1
 else (bif Nat.ble i 8508 then .room 7 1
 else .room 7 2)))
 else (bif Nat.ble i 8512 then (bif Nat.ble i 8510 then .room 7 2
 else (bif Nat.ble i 8511 then .room 7 2
 else .room 7 2))
 else (bif Nat.ble i 8513 then .degree 8 1
 else (bif Nat.ble i 8514 then .degree 8 1
 else .degree 8 1))))
 else (bif Nat.ble i 8521 then (bif Nat.ble i 8518 then (bif Nat.ble i 8516 then .degree 8 1
 else (bif Nat.ble i 8517 then .degree 8 1
 else .degree 8 1))
 else (bif Nat.ble i 8519 then .degree 8 1
 else (bif Nat.ble i 8520 then .degree 8 1
 else .degree 8 1)))
 else (bif Nat.ble i 8524 then (bif Nat.ble i 8522 then .degree 8 1
 else (bif Nat.ble i 8523 then .degree 8 1
 else .degree 8 1))
 else (bif Nat.ble i 8525 then .degree 8 1
 else (bif Nat.ble i 8526 then .degree 8 1
 else .degree 8 1))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 8551 then (bif Nat.ble i 8539 then (bif Nat.ble i 8533 then (bif Nat.ble i 8530 then (bif Nat.ble i 8528 then .degree 8 1
 else (bif Nat.ble i 8529 then .degree 8 1
 else .degree 8 1))
 else (bif Nat.ble i 8531 then .degree 8 1
 else (bif Nat.ble i 8532 then .degree 8 1
 else .degree 8 1)))
 else (bif Nat.ble i 8536 then (bif Nat.ble i 8534 then .degree 8 3
 else (bif Nat.ble i 8535 then .degree 8 3
 else .degree 8 3))
 else (bif Nat.ble i 8537 then .degree 8 3
 else (bif Nat.ble i 8538 then .degree 8 3
 else .degree 8 3))))
 else (bif Nat.ble i 8545 then (bif Nat.ble i 8542 then (bif Nat.ble i 8540 then .degree 8 3
 else (bif Nat.ble i 8541 then .degree 8 3
 else .degree 8 3))
 else (bif Nat.ble i 8543 then .degree 8 3
 else (bif Nat.ble i 8544 then .degree 8 3
 else .degree 8 4)))
 else (bif Nat.ble i 8548 then (bif Nat.ble i 8546 then .degree 8 4
 else (bif Nat.ble i 8547 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8549 then .degree 8 4
 else (bif Nat.ble i 8550 then .degree 8 4
 else .degree 8 4)))))
 else (bif Nat.ble i 8563 then (bif Nat.ble i 8557 then (bif Nat.ble i 8554 then (bif Nat.ble i 8552 then .degree 8 4
 else (bif Nat.ble i 8553 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8555 then .degree 8 4
 else (bif Nat.ble i 8556 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8560 then (bif Nat.ble i 8558 then .degree 8 4
 else (bif Nat.ble i 8559 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8561 then .degree 8 4
 else (bif Nat.ble i 8562 then .degree 8 4
 else .degree 8 4))))
 else (bif Nat.ble i 8569 then (bif Nat.ble i 8566 then (bif Nat.ble i 8564 then .degree 8 4
 else (bif Nat.ble i 8565 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8567 then .degree 8 4
 else (bif Nat.ble i 8568 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8572 then (bif Nat.ble i 8570 then .degree 8 4
 else (bif Nat.ble i 8571 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8573 then .degree 8 4
 else (bif Nat.ble i 8574 then .degree 8 4
 else .degree 8 4))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 8599 then (bif Nat.ble i 8587 then (bif Nat.ble i 8581 then (bif Nat.ble i 8578 then (bif Nat.ble i 8576 then .degree 8 4
 else (bif Nat.ble i 8577 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8579 then .degree 8 4
 else (bif Nat.ble i 8580 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8584 then (bif Nat.ble i 8582 then .degree 8 4
 else (bif Nat.ble i 8583 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8585 then .degree 8 4
 else (bif Nat.ble i 8586 then .degree 8 4
 else .degree 8 4))))
 else (bif Nat.ble i 8593 then (bif Nat.ble i 8590 then (bif Nat.ble i 8588 then .degree 8 4
 else (bif Nat.ble i 8589 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8591 then .degree 8 4
 else (bif Nat.ble i 8592 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8596 then (bif Nat.ble i 8594 then .degree 8 4
 else (bif Nat.ble i 8595 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8597 then .degree 8 4
 else (bif Nat.ble i 8598 then .degree 8 4
 else .degree 8 4)))))
 else (bif Nat.ble i 8611 then (bif Nat.ble i 8605 then (bif Nat.ble i 8602 then (bif Nat.ble i 8600 then .degree 8 4
 else (bif Nat.ble i 8601 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8603 then .degree 8 4
 else (bif Nat.ble i 8604 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8608 then (bif Nat.ble i 8606 then .degree 8 4
 else (bif Nat.ble i 8607 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8609 then .degree 8 4
 else (bif Nat.ble i 8610 then .degree 8 4
 else .degree 8 4))))
 else (bif Nat.ble i 8617 then (bif Nat.ble i 8614 then (bif Nat.ble i 8612 then .degree 8 4
 else (bif Nat.ble i 8613 then .degree 8 4
 else .degree 8 4))
 else (bif Nat.ble i 8615 then .degree 8 4
 else (bif Nat.ble i 8616 then .degree 8 4
 else .degree 8 4)))
 else (bif Nat.ble i 8620 then (bif Nat.ble i 8618 then .degree 8 4
 else (bif Nat.ble i 8619 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8621 then .degree 8 5
 else (bif Nat.ble i 8622 then .degree 8 5
 else .degree 8 5))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 8647 then (bif Nat.ble i 8635 then (bif Nat.ble i 8629 then (bif Nat.ble i 8626 then (bif Nat.ble i 8624 then .degree 8 5
 else (bif Nat.ble i 8625 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8627 then .degree 8 5
 else (bif Nat.ble i 8628 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8632 then (bif Nat.ble i 8630 then .degree 8 5
 else (bif Nat.ble i 8631 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8633 then .degree 8 5
 else (bif Nat.ble i 8634 then .degree 8 5
 else .degree 8 5))))
 else (bif Nat.ble i 8641 then (bif Nat.ble i 8638 then (bif Nat.ble i 8636 then .degree 8 5
 else (bif Nat.ble i 8637 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8639 then .degree 8 5
 else (bif Nat.ble i 8640 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8644 then (bif Nat.ble i 8642 then .degree 8 5
 else (bif Nat.ble i 8643 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8645 then .degree 8 5
 else (bif Nat.ble i 8646 then .degree 8 5
 else .degree 8 5)))))
 else (bif Nat.ble i 8659 then (bif Nat.ble i 8653 then (bif Nat.ble i 8650 then (bif Nat.ble i 8648 then .degree 8 5
 else (bif Nat.ble i 8649 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8651 then .degree 8 5
 else (bif Nat.ble i 8652 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8656 then (bif Nat.ble i 8654 then .degree 8 5
 else (bif Nat.ble i 8655 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8657 then .degree 8 5
 else (bif Nat.ble i 8658 then .degree 8 5
 else .degree 8 5))))
 else (bif Nat.ble i 8665 then (bif Nat.ble i 8662 then (bif Nat.ble i 8660 then .degree 8 5
 else (bif Nat.ble i 8661 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8663 then .degree 8 5
 else (bif Nat.ble i 8664 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8668 then (bif Nat.ble i 8666 then .degree 8 5
 else (bif Nat.ble i 8667 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8669 then .degree 8 5
 else (bif Nat.ble i 8670 then .degree 8 5
 else .degree 8 5))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 8695 then (bif Nat.ble i 8683 then (bif Nat.ble i 8677 then (bif Nat.ble i 8674 then (bif Nat.ble i 8672 then .degree 8 5
 else (bif Nat.ble i 8673 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8675 then .degree 8 5
 else (bif Nat.ble i 8676 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8680 then (bif Nat.ble i 8678 then .degree 8 5
 else (bif Nat.ble i 8679 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8681 then .degree 8 5
 else (bif Nat.ble i 8682 then .degree 8 5
 else .degree 8 5))))
 else (bif Nat.ble i 8689 then (bif Nat.ble i 8686 then (bif Nat.ble i 8684 then .degree 8 5
 else (bif Nat.ble i 8685 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8687 then .degree 8 5
 else (bif Nat.ble i 8688 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8692 then (bif Nat.ble i 8690 then .degree 8 5
 else (bif Nat.ble i 8691 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8693 then .degree 8 5
 else (bif Nat.ble i 8694 then .degree 8 5
 else .degree 8 5)))))
 else (bif Nat.ble i 8707 then (bif Nat.ble i 8701 then (bif Nat.ble i 8698 then (bif Nat.ble i 8696 then .degree 8 5
 else (bif Nat.ble i 8697 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8699 then .degree 8 5
 else (bif Nat.ble i 8700 then .degree 8 5
 else .degree 8 5)))
 else (bif Nat.ble i 8704 then (bif Nat.ble i 8702 then .degree 8 5
 else (bif Nat.ble i 8703 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8705 then .degree 8 5
 else (bif Nat.ble i 8706 then .degree 8 5
 else .degree 8 5))))
 else (bif Nat.ble i 8713 then (bif Nat.ble i 8710 then (bif Nat.ble i 8708 then .degree 8 5
 else (bif Nat.ble i 8709 then .degree 8 5
 else .degree 8 5))
 else (bif Nat.ble i 8711 then .orderD 8 9 false
 else (bif Nat.ble i 8712 then .orderD 8 9 true
 else .exclusive 8)))
 else (bif Nat.ble i 8716 then (bif Nat.ble i 8714 then .double 8 0 false
 else (bif Nat.ble i 8715 then .double 8 0 false
 else .double 8 0 false))
 else (bif Nat.ble i 8717 then .double 8 0 false
 else (bif Nat.ble i 8718 then .double 8 0 false
 else .double 8 0 false))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 8743 then (bif Nat.ble i 8731 then (bif Nat.ble i 8725 then (bif Nat.ble i 8722 then (bif Nat.ble i 8720 then .double 8 0 true
 else (bif Nat.ble i 8721 then .double 8 1 false
 else .double 8 1 false))
 else (bif Nat.ble i 8723 then .double 8 1 false
 else (bif Nat.ble i 8724 then .double 8 1 false
 else .double 8 1 false)))
 else (bif Nat.ble i 8728 then (bif Nat.ble i 8726 then .double 8 1 false
 else (bif Nat.ble i 8727 then .double 8 2 false
 else .double 8 2 false))
 else (bif Nat.ble i 8729 then .double 8 2 false
 else (bif Nat.ble i 8730 then .double 8 2 false
 else .double 8 2 false))))
 else (bif Nat.ble i 8737 then (bif Nat.ble i 8734 then (bif Nat.ble i 8732 then .double 8 2 false
 else (bif Nat.ble i 8733 then .double 8 3 false
 else .double 8 3 false))
 else (bif Nat.ble i 8735 then .double 8 3 false
 else (bif Nat.ble i 8736 then .double 8 3 false
 else .double 8 3 false)))
 else (bif Nat.ble i 8740 then (bif Nat.ble i 8738 then .double 8 3 false
 else (bif Nat.ble i 8739 then .double 8 3 true
 else .room 8 1))
 else (bif Nat.ble i 8741 then .room 8 1
 else (bif Nat.ble i 8742 then .room 8 1
 else .room 8 1)))))
 else (bif Nat.ble i 8755 then (bif Nat.ble i 8749 then (bif Nat.ble i 8746 then (bif Nat.ble i 8744 then .room 8 1
 else (bif Nat.ble i 8745 then .room 8 2
 else .room 8 2))
 else (bif Nat.ble i 8747 then .room 8 2
 else (bif Nat.ble i 8748 then .room 8 2
 else .degree 9 1)))
 else (bif Nat.ble i 8752 then (bif Nat.ble i 8750 then .degree 9 1
 else (bif Nat.ble i 8751 then .degree 9 1
 else .degree 9 1))
 else (bif Nat.ble i 8753 then .degree 9 1
 else (bif Nat.ble i 8754 then .degree 9 1
 else .degree 9 1))))
 else (bif Nat.ble i 8761 then (bif Nat.ble i 8758 then (bif Nat.ble i 8756 then .degree 9 1
 else (bif Nat.ble i 8757 then .degree 9 1
 else .degree 9 1))
 else (bif Nat.ble i 8759 then .degree 9 1
 else (bif Nat.ble i 8760 then .degree 9 1
 else .degree 9 1)))
 else (bif Nat.ble i 8764 then (bif Nat.ble i 8762 then .degree 9 1
 else (bif Nat.ble i 8763 then .degree 9 1
 else .degree 9 1))
 else (bif Nat.ble i 8765 then .degree 9 1
 else (bif Nat.ble i 8766 then .degree 9 1
 else .degree 9 1))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 8791 then (bif Nat.ble i 8779 then (bif Nat.ble i 8773 then (bif Nat.ble i 8770 then (bif Nat.ble i 8768 then .degree 9 1
 else (bif Nat.ble i 8769 then .degree 9 1
 else .degree 9 1))
 else (bif Nat.ble i 8771 then .degree 9 1
 else (bif Nat.ble i 8772 then .degree 9 1
 else .degree 9 1)))
 else (bif Nat.ble i 8776 then (bif Nat.ble i 8774 then .degree 9 1
 else (bif Nat.ble i 8775 then .degree 9 1
 else .degree 9 1))
 else (bif Nat.ble i 8777 then .degree 9 1
 else (bif Nat.ble i 8778 then .degree 9 1
 else .degree 9 3))))
 else (bif Nat.ble i 8785 then (bif Nat.ble i 8782 then (bif Nat.ble i 8780 then .degree 9 3
 else (bif Nat.ble i 8781 then .degree 9 3
 else .degree 9 3))
 else (bif Nat.ble i 8783 then .degree 9 3
 else (bif Nat.ble i 8784 then .degree 9 4
 else .degree 9 4)))
 else (bif Nat.ble i 8788 then (bif Nat.ble i 8786 then .degree 9 4
 else (bif Nat.ble i 8787 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8789 then .degree 9 4
 else (bif Nat.ble i 8790 then .degree 9 4
 else .degree 9 4)))))
 else (bif Nat.ble i 8803 then (bif Nat.ble i 8797 then (bif Nat.ble i 8794 then (bif Nat.ble i 8792 then .degree 9 4
 else (bif Nat.ble i 8793 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8795 then .degree 9 4
 else (bif Nat.ble i 8796 then .degree 9 4
 else .degree 9 4)))
 else (bif Nat.ble i 8800 then (bif Nat.ble i 8798 then .degree 9 4
 else (bif Nat.ble i 8799 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8801 then .degree 9 4
 else (bif Nat.ble i 8802 then .degree 9 4
 else .degree 9 4))))
 else (bif Nat.ble i 8809 then (bif Nat.ble i 8806 then (bif Nat.ble i 8804 then .degree 9 4
 else (bif Nat.ble i 8805 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8807 then .degree 9 4
 else (bif Nat.ble i 8808 then .degree 9 4
 else .degree 9 4)))
 else (bif Nat.ble i 8812 then (bif Nat.ble i 8810 then .degree 9 4
 else (bif Nat.ble i 8811 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8813 then .degree 9 4
 else (bif Nat.ble i 8814 then .degree 9 4
 else .degree 9 4))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 8839 then (bif Nat.ble i 8827 then (bif Nat.ble i 8821 then (bif Nat.ble i 8818 then (bif Nat.ble i 8816 then .degree 9 4
 else (bif Nat.ble i 8817 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8819 then .degree 9 4
 else (bif Nat.ble i 8820 then .degree 9 4
 else .degree 9 4)))
 else (bif Nat.ble i 8824 then (bif Nat.ble i 8822 then .degree 9 4
 else (bif Nat.ble i 8823 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8825 then .degree 9 4
 else (bif Nat.ble i 8826 then .degree 9 4
 else .degree 9 4))))
 else (bif Nat.ble i 8833 then (bif Nat.ble i 8830 then (bif Nat.ble i 8828 then .degree 9 4
 else (bif Nat.ble i 8829 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8831 then .degree 9 4
 else (bif Nat.ble i 8832 then .degree 9 4
 else .degree 9 4)))
 else (bif Nat.ble i 8836 then (bif Nat.ble i 8834 then .degree 9 4
 else (bif Nat.ble i 8835 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8837 then .degree 9 4
 else (bif Nat.ble i 8838 then .degree 9 4
 else .degree 9 4)))))
 else (bif Nat.ble i 8851 then (bif Nat.ble i 8845 then (bif Nat.ble i 8842 then (bif Nat.ble i 8840 then .degree 9 4
 else (bif Nat.ble i 8841 then .degree 9 4
 else .degree 9 4))
 else (bif Nat.ble i 8843 then .degree 9 5
 else (bif Nat.ble i 8844 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8848 then (bif Nat.ble i 8846 then .degree 9 5
 else (bif Nat.ble i 8847 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8849 then .degree 9 5
 else (bif Nat.ble i 8850 then .degree 9 5
 else .degree 9 5))))
 else (bif Nat.ble i 8857 then (bif Nat.ble i 8854 then (bif Nat.ble i 8852 then .degree 9 5
 else (bif Nat.ble i 8853 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8855 then .degree 9 5
 else (bif Nat.ble i 8856 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8860 then (bif Nat.ble i 8858 then .degree 9 5
 else (bif Nat.ble i 8859 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8861 then .degree 9 5
 else (bif Nat.ble i 8862 then .degree 9 5
 else .degree 9 5))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 8887 then (bif Nat.ble i 8875 then (bif Nat.ble i 8869 then (bif Nat.ble i 8866 then (bif Nat.ble i 8864 then .degree 9 5
 else (bif Nat.ble i 8865 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8867 then .degree 9 5
 else (bif Nat.ble i 8868 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8872 then (bif Nat.ble i 8870 then .degree 9 5
 else (bif Nat.ble i 8871 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8873 then .degree 9 5
 else (bif Nat.ble i 8874 then .degree 9 5
 else .degree 9 5))))
 else (bif Nat.ble i 8881 then (bif Nat.ble i 8878 then (bif Nat.ble i 8876 then .degree 9 5
 else (bif Nat.ble i 8877 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8879 then .degree 9 5
 else (bif Nat.ble i 8880 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8884 then (bif Nat.ble i 8882 then .degree 9 5
 else (bif Nat.ble i 8883 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8885 then .degree 9 5
 else (bif Nat.ble i 8886 then .degree 9 5
 else .degree 9 5)))))
 else (bif Nat.ble i 8899 then (bif Nat.ble i 8893 then (bif Nat.ble i 8890 then (bif Nat.ble i 8888 then .degree 9 5
 else (bif Nat.ble i 8889 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8891 then .degree 9 5
 else (bif Nat.ble i 8892 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8896 then (bif Nat.ble i 8894 then .degree 9 5
 else (bif Nat.ble i 8895 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8897 then .degree 9 5
 else (bif Nat.ble i 8898 then .degree 9 5
 else .degree 9 5))))
 else (bif Nat.ble i 8905 then (bif Nat.ble i 8902 then (bif Nat.ble i 8900 then .degree 9 5
 else (bif Nat.ble i 8901 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8903 then .degree 9 5
 else (bif Nat.ble i 8904 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8908 then (bif Nat.ble i 8906 then .degree 9 5
 else (bif Nat.ble i 8907 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8909 then .degree 9 5
 else (bif Nat.ble i 8910 then .degree 9 5
 else .degree 9 5))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 8935 then (bif Nat.ble i 8923 then (bif Nat.ble i 8917 then (bif Nat.ble i 8914 then (bif Nat.ble i 8912 then .degree 9 5
 else (bif Nat.ble i 8913 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8915 then .degree 9 5
 else (bif Nat.ble i 8916 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8920 then (bif Nat.ble i 8918 then .degree 9 5
 else (bif Nat.ble i 8919 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8921 then .degree 9 5
 else (bif Nat.ble i 8922 then .degree 9 5
 else .degree 9 5))))
 else (bif Nat.ble i 8929 then (bif Nat.ble i 8926 then (bif Nat.ble i 8924 then .degree 9 5
 else (bif Nat.ble i 8925 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8927 then .degree 9 5
 else (bif Nat.ble i 8928 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8932 then (bif Nat.ble i 8930 then .degree 9 5
 else (bif Nat.ble i 8931 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8933 then .degree 9 5
 else (bif Nat.ble i 8934 then .degree 9 5
 else .degree 9 5)))))
 else (bif Nat.ble i 8947 then (bif Nat.ble i 8941 then (bif Nat.ble i 8938 then (bif Nat.ble i 8936 then .degree 9 5
 else (bif Nat.ble i 8937 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8939 then .degree 9 5
 else (bif Nat.ble i 8940 then .degree 9 5
 else .degree 9 5)))
 else (bif Nat.ble i 8944 then (bif Nat.ble i 8942 then .degree 9 5
 else (bif Nat.ble i 8943 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8945 then .degree 9 5
 else (bif Nat.ble i 8946 then .degree 9 5
 else .degree 9 5))))
 else (bif Nat.ble i 8953 then (bif Nat.ble i 8950 then (bif Nat.ble i 8948 then .degree 9 5
 else (bif Nat.ble i 8949 then .degree 9 5
 else .degree 9 5))
 else (bif Nat.ble i 8951 then .orderD 9 10 false
 else (bif Nat.ble i 8952 then .orderD 9 10 true
 else .exclusive 9)))
 else (bif Nat.ble i 8956 then (bif Nat.ble i 8954 then .double 9 0 false
 else (bif Nat.ble i 8955 then .double 9 0 false
 else .double 9 0 false))
 else (bif Nat.ble i 8957 then .double 9 0 false
 else (bif Nat.ble i 8958 then .double 9 0 false
 else .double 9 0 false))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 8983 then (bif Nat.ble i 8971 then (bif Nat.ble i 8965 then (bif Nat.ble i 8962 then (bif Nat.ble i 8960 then .double 9 1 false
 else (bif Nat.ble i 8961 then .double 9 1 false
 else .double 9 1 false))
 else (bif Nat.ble i 8963 then .double 9 1 false
 else (bif Nat.ble i 8964 then .double 9 1 false
 else .double 9 1 false)))
 else (bif Nat.ble i 8968 then (bif Nat.ble i 8966 then .double 9 1 true
 else (bif Nat.ble i 8967 then .double 9 1 true
 else .double 9 2 false))
 else (bif Nat.ble i 8969 then .double 9 2 false
 else (bif Nat.ble i 8970 then .double 9 2 false
 else .double 9 2 false))))
 else (bif Nat.ble i 8977 then (bif Nat.ble i 8974 then (bif Nat.ble i 8972 then .double 9 2 false
 else (bif Nat.ble i 8973 then .double 9 2 false
 else .double 9 2 true))
 else (bif Nat.ble i 8975 then .double 9 2 true
 else (bif Nat.ble i 8976 then .double 9 3 false
 else .double 9 3 false)))
 else (bif Nat.ble i 8980 then (bif Nat.ble i 8978 then .double 9 3 false
 else (bif Nat.ble i 8979 then .double 9 3 false
 else .room 9 1))
 else (bif Nat.ble i 8981 then .room 9 1
 else (bif Nat.ble i 8982 then .room 9 1
 else .room 9 1)))))
 else (bif Nat.ble i 8995 then (bif Nat.ble i 8989 then (bif Nat.ble i 8986 then (bif Nat.ble i 8984 then .room 9 1
 else (bif Nat.ble i 8985 then .room 9 2
 else .room 9 2))
 else (bif Nat.ble i 8987 then .room 9 2
 else (bif Nat.ble i 8988 then .room 9 2
 else .degree 10 1)))
 else (bif Nat.ble i 8992 then (bif Nat.ble i 8990 then .degree 10 1
 else (bif Nat.ble i 8991 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 8993 then .degree 10 1
 else (bif Nat.ble i 8994 then .degree 10 1
 else .degree 10 1))))
 else (bif Nat.ble i 9001 then (bif Nat.ble i 8998 then (bif Nat.ble i 8996 then .degree 10 1
 else (bif Nat.ble i 8997 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 8999 then .degree 10 1
 else (bif Nat.ble i 9000 then .degree 10 1
 else .degree 10 1)))
 else (bif Nat.ble i 9004 then (bif Nat.ble i 9002 then .degree 10 1
 else (bif Nat.ble i 9003 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 9005 then .degree 10 1
 else (bif Nat.ble i 9006 then .degree 10 1
 else .degree 10 1))))))

private def why816 (i : Nat) : Reason :=
 (bif Nat.ble i 9031 then (bif Nat.ble i 9019 then (bif Nat.ble i 9013 then (bif Nat.ble i 9010 then (bif Nat.ble i 9008 then .degree 10 1
 else (bif Nat.ble i 9009 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 9011 then .degree 10 1
 else (bif Nat.ble i 9012 then .degree 10 1
 else .degree 10 1)))
 else (bif Nat.ble i 9016 then (bif Nat.ble i 9014 then .degree 10 1
 else (bif Nat.ble i 9015 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 9017 then .degree 10 1
 else (bif Nat.ble i 9018 then .degree 10 1
 else .degree 10 1))))
 else (bif Nat.ble i 9025 then (bif Nat.ble i 9022 then (bif Nat.ble i 9020 then .degree 10 1
 else (bif Nat.ble i 9021 then .degree 10 1
 else .degree 10 1))
 else (bif Nat.ble i 9023 then .degree 10 1
 else (bif Nat.ble i 9024 then .degree 10 1
 else .degree 10 2)))
 else (bif Nat.ble i 9028 then (bif Nat.ble i 9026 then .degree 10 3
 else (bif Nat.ble i 9027 then .degree 10 3
 else .degree 10 3))
 else (bif Nat.ble i 9029 then .degree 10 4
 else (bif Nat.ble i 9030 then .degree 10 4
 else .degree 10 5)))))
 else (bif Nat.ble i 9043 then (bif Nat.ble i 9037 then (bif Nat.ble i 9034 then (bif Nat.ble i 9032 then .degree 10 5
 else (bif Nat.ble i 9033 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9035 then .degree 10 5
 else (bif Nat.ble i 9036 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9040 then (bif Nat.ble i 9038 then .degree 10 5
 else (bif Nat.ble i 9039 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9041 then .degree 10 5
 else (bif Nat.ble i 9042 then .degree 10 5
 else .degree 10 5))))
 else (bif Nat.ble i 9049 then (bif Nat.ble i 9046 then (bif Nat.ble i 9044 then .degree 10 5
 else (bif Nat.ble i 9045 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9047 then .degree 10 5
 else (bif Nat.ble i 9048 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9052 then (bif Nat.ble i 9050 then .degree 10 5
 else (bif Nat.ble i 9051 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9053 then .degree 10 5
 else (bif Nat.ble i 9054 then .degree 10 5
 else .degree 10 5))))))

private def why864 (i : Nat) : Reason :=
 (bif Nat.ble i 9079 then (bif Nat.ble i 9067 then (bif Nat.ble i 9061 then (bif Nat.ble i 9058 then (bif Nat.ble i 9056 then .degree 10 5
 else (bif Nat.ble i 9057 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9059 then .degree 10 5
 else (bif Nat.ble i 9060 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9064 then (bif Nat.ble i 9062 then .degree 10 5
 else (bif Nat.ble i 9063 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9065 then .degree 10 5
 else (bif Nat.ble i 9066 then .degree 10 5
 else .degree 10 5))))
 else (bif Nat.ble i 9073 then (bif Nat.ble i 9070 then (bif Nat.ble i 9068 then .degree 10 5
 else (bif Nat.ble i 9069 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9071 then .degree 10 5
 else (bif Nat.ble i 9072 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9076 then (bif Nat.ble i 9074 then .degree 10 5
 else (bif Nat.ble i 9075 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9077 then .degree 10 5
 else (bif Nat.ble i 9078 then .degree 10 5
 else .degree 10 5)))))
 else (bif Nat.ble i 9091 then (bif Nat.ble i 9085 then (bif Nat.ble i 9082 then (bif Nat.ble i 9080 then .degree 10 5
 else (bif Nat.ble i 9081 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9083 then .degree 10 5
 else (bif Nat.ble i 9084 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9088 then (bif Nat.ble i 9086 then .degree 10 5
 else (bif Nat.ble i 9087 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9089 then .degree 10 5
 else (bif Nat.ble i 9090 then .degree 10 5
 else .degree 10 5))))
 else (bif Nat.ble i 9097 then (bif Nat.ble i 9094 then (bif Nat.ble i 9092 then .degree 10 5
 else (bif Nat.ble i 9093 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9095 then .degree 10 5
 else (bif Nat.ble i 9096 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9100 then (bif Nat.ble i 9098 then .degree 10 5
 else (bif Nat.ble i 9099 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9101 then .degree 10 5
 else (bif Nat.ble i 9102 then .degree 10 5
 else .degree 10 5))))))

private def why912 (i : Nat) : Reason :=
 (bif Nat.ble i 9127 then (bif Nat.ble i 9115 then (bif Nat.ble i 9109 then (bif Nat.ble i 9106 then (bif Nat.ble i 9104 then .degree 10 5
 else (bif Nat.ble i 9105 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9107 then .degree 10 5
 else (bif Nat.ble i 9108 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9112 then (bif Nat.ble i 9110 then .degree 10 5
 else (bif Nat.ble i 9111 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9113 then .degree 10 5
 else (bif Nat.ble i 9114 then .degree 10 5
 else .degree 10 5))))
 else (bif Nat.ble i 9121 then (bif Nat.ble i 9118 then (bif Nat.ble i 9116 then .degree 10 5
 else (bif Nat.ble i 9117 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9119 then .degree 10 5
 else (bif Nat.ble i 9120 then .degree 10 5
 else .degree 10 5)))
 else (bif Nat.ble i 9124 then (bif Nat.ble i 9122 then .degree 10 5
 else (bif Nat.ble i 9123 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9125 then .degree 10 5
 else (bif Nat.ble i 9126 then .degree 10 5
 else .degree 10 5)))))
 else (bif Nat.ble i 9139 then (bif Nat.ble i 9133 then (bif Nat.ble i 9130 then (bif Nat.ble i 9128 then .degree 10 5
 else (bif Nat.ble i 9129 then .degree 10 5
 else .degree 10 5))
 else (bif Nat.ble i 9131 then .degree 10 5
 else (bif Nat.ble i 9132 then .degree 10 5
 else .exclusive 10)))
 else (bif Nat.ble i 9136 then (bif Nat.ble i 9134 then .double 10 0 false
 else (bif Nat.ble i 9135 then .double 10 0 false
 else .double 10 0 false))
 else (bif Nat.ble i 9137 then .double 10 0 false
 else (bif Nat.ble i 9138 then .double 10 0 false
 else .double 10 0 false))))
 else (bif Nat.ble i 9145 then (bif Nat.ble i 9142 then (bif Nat.ble i 9140 then .double 10 1 false
 else (bif Nat.ble i 9141 then .double 10 1 false
 else .double 10 1 false))
 else (bif Nat.ble i 9143 then .double 10 1 false
 else (bif Nat.ble i 9144 then .double 10 1 false
 else .double 10 1 false)))
 else (bif Nat.ble i 9148 then (bif Nat.ble i 9146 then .double 10 2 false
 else (bif Nat.ble i 9147 then .double 10 2 false
 else .double 10 2 false))
 else (bif Nat.ble i 9149 then .double 10 2 false
 else (bif Nat.ble i 9150 then .double 10 2 false
 else .double 10 2 false))))))

private def why960 (i : Nat) : Reason :=
 (bif Nat.ble i 9175 then (bif Nat.ble i 9163 then (bif Nat.ble i 9157 then (bif Nat.ble i 9154 then (bif Nat.ble i 9152 then .double 10 3 false
 else (bif Nat.ble i 9153 then .double 10 3 false
 else .double 10 3 false))
 else (bif Nat.ble i 9155 then .double 10 3 false
 else (bif Nat.ble i 9156 then .double 10 3 false
 else .double 10 3 false)))
 else (bif Nat.ble i 9160 then (bif Nat.ble i 9158 then .room 10 2
 else (bif Nat.ble i 9159 then .room 10 2
 else .room 10 2))
 else (bif Nat.ble i 9161 then .room 10 2
 else (bif Nat.ble i 9162 then .census 0 0
 else .census 0 2))))
 else (bif Nat.ble i 9169 then (bif Nat.ble i 9166 then (bif Nat.ble i 9164 then .census 0 4
 else (bif Nat.ble i 9165 then .census 0 5
 else .census 0 6))
 else (bif Nat.ble i 9167 then .census 0 7
 else (bif Nat.ble i 9168 then .census 0 8
 else .census 0 9)))
 else (bif Nat.ble i 9172 then (bif Nat.ble i 9170 then .census 0 10
 else (bif Nat.ble i 9171 then .census 0 11
 else .census 1 1))
 else (bif Nat.ble i 9173 then .census 1 3
 else (bif Nat.ble i 9174 then .census 1 5
 else .census 1 6)))))
 else (bif Nat.ble i 9187 then (bif Nat.ble i 9181 then (bif Nat.ble i 9178 then (bif Nat.ble i 9176 then .census 1 7
 else (bif Nat.ble i 9177 then .census 1 8
 else .census 1 9))
 else (bif Nat.ble i 9179 then .census 1 10
 else (bif Nat.ble i 9180 then .census 2 0
 else .census 2 2)))
 else (bif Nat.ble i 9184 then (bif Nat.ble i 9182 then .census 2 4
 else (bif Nat.ble i 9183 then .census 2 6
 else .census 2 7))
 else (bif Nat.ble i 9185 then .census 2 8
 else (bif Nat.ble i 9186 then .census 2 9
 else .census 3 1))))
 else (bif Nat.ble i 9193 then (bif Nat.ble i 9190 then (bif Nat.ble i 9188 then .census 3 3
 else (bif Nat.ble i 9189 then .census 3 5
 else .census 3 7))
 else (bif Nat.ble i 9191 then .census 3 8
 else (bif Nat.ble i 9192 then .census 4 0
 else .census 4 2)))
 else (bif Nat.ble i 9196 then (bif Nat.ble i 9194 then .census 4 4
 else (bif Nat.ble i 9195 then .census 4 6
 else .census 5 0))
 else (bif Nat.ble i 9197 then .census 5 1
 else (bif Nat.ble i 9198 then .census 5 3
 else .census 5 5))))))

private def why1008 (i : Nat) : Reason :=
 (bif Nat.ble i 9223 then (bif Nat.ble i 9211 then (bif Nat.ble i 9205 then (bif Nat.ble i 9202 then (bif Nat.ble i 9200 then .census 6 0
 else (bif Nat.ble i 9201 then .census 6 1
 else .census 6 2))
 else (bif Nat.ble i 9203 then .census 6 4
 else (bif Nat.ble i 9204 then .census 7 0
 else .census 7 1)))
 else (bif Nat.ble i 9208 then (bif Nat.ble i 9206 then .census 7 2
 else (bif Nat.ble i 9207 then .census 7 3
 else .census 8 0))
 else (bif Nat.ble i 9209 then .census 8 1
 else (bif Nat.ble i 9210 then .census 8 2
 else .census 8 3))))
 else (bif Nat.ble i 9217 then (bif Nat.ble i 9214 then (bif Nat.ble i 9212 then .census 9 0
 else (bif Nat.ble i 9213 then .census 9 1
 else .census 9 2))
 else (bif Nat.ble i 9215 then .census 10 0
 else (bif Nat.ble i 9216 then .census 10 1
 else .census 11 0)))
 else (bif Nat.ble i 9220 then (bif Nat.ble i 9218 then .order 11 12 0
 else (bif Nat.ble i 9219 then .order 11 12 1
 else .order 11 12 2))
 else (bif Nat.ble i 9221 then .order 11 12 2
 else (bif Nat.ble i 9222 then .order 11 12 3
 else .order 11 12 3)))))
 else (bif Nat.ble i 9235 then (bif Nat.ble i 9229 then (bif Nat.ble i 9226 then (bif Nat.ble i 9224 then .order 11 12 3
 else (bif Nat.ble i 9225 then .order 11 12 4
 else .order 11 12 4))
 else (bif Nat.ble i 9227 then .order 11 12 4
 else (bif Nat.ble i 9228 then .order 11 12 4
 else .order 11 12 5)))
 else (bif Nat.ble i 9232 then (bif Nat.ble i 9230 then .order 11 12 5
 else (bif Nat.ble i 9231 then .order 11 12 5
 else .order 11 12 6))
 else (bif Nat.ble i 9233 then .order 11 12 7
 else (bif Nat.ble i 9234 then .order 11 12 7
 else .order 11 12 7))))
 else (bif Nat.ble i 9241 then (bif Nat.ble i 9238 then (bif Nat.ble i 9236 then .order 12 13 0
 else (bif Nat.ble i 9237 then .order 12 13 1
 else .order 12 13 2))
 else (bif Nat.ble i 9239 then .order 12 13 2
 else (bif Nat.ble i 9240 then .order 12 13 3
 else .order 12 13 3)))
 else (bif Nat.ble i 9244 then (bif Nat.ble i 9242 then .order 12 13 3
 else (bif Nat.ble i 9243 then .order 12 13 4
 else .order 12 13 4))
 else (bif Nat.ble i 9245 then .order 12 13 4
 else (bif Nat.ble i 9246 then .order 12 13 4
 else .order 12 13 4))))))

private def why1056 (i : Nat) : Reason :=
 (bif Nat.ble i 9271 then (bif Nat.ble i 9259 then (bif Nat.ble i 9253 then (bif Nat.ble i 9250 then (bif Nat.ble i 9248 then .order 12 13 4
 else (bif Nat.ble i 9249 then .order 12 13 5
 else .order 12 13 5))
 else (bif Nat.ble i 9251 then .order 12 13 5
 else (bif Nat.ble i 9252 then .order 12 13 6
 else .order 13 14 0)))
 else (bif Nat.ble i 9256 then (bif Nat.ble i 9254 then .order 13 14 1
 else (bif Nat.ble i 9255 then .order 13 14 2
 else .order 13 14 2))
 else (bif Nat.ble i 9257 then .order 13 14 3
 else (bif Nat.ble i 9258 then .order 13 14 3
 else .order 13 14 4))))
 else (bif Nat.ble i 9265 then (bif Nat.ble i 9262 then (bif Nat.ble i 9260 then .order 13 14 4
 else (bif Nat.ble i 9261 then .order 13 14 4
 else .order 15 16 0))
 else (bif Nat.ble i 9263 then .order 15 16 1
 else (bif Nat.ble i 9264 then .order 15 16 2
 else .order 15 16 2)))
 else (bif Nat.ble i 9268 then (bif Nat.ble i 9266 then .order 15 16 3
 else (bif Nat.ble i 9267 then .order 15 16 3
 else .order 15 16 3))
 else (bif Nat.ble i 9269 then .order 15 16 4
 else (bif Nat.ble i 9270 then .order 15 16 4
 else .order 15 16 4)))))
 else (bif Nat.ble i 9283 then (bif Nat.ble i 9277 then (bif Nat.ble i 9274 then (bif Nat.ble i 9272 then .order 15 16 4
 else (bif Nat.ble i 9273 then .order 15 16 5
 else .order 15 16 5))
 else (bif Nat.ble i 9275 then .order 15 16 5
 else (bif Nat.ble i 9276 then .order 15 16 8
 else .order 16 17 0)))
 else (bif Nat.ble i 9280 then (bif Nat.ble i 9278 then .order 16 17 1
 else (bif Nat.ble i 9279 then .order 16 17 2
 else .order 16 17 2))
 else (bif Nat.ble i 9281 then .order 16 17 3
 else (bif Nat.ble i 9282 then .order 16 17 3
 else .order 16 17 3))))
 else (bif Nat.ble i 9289 then (bif Nat.ble i 9286 then (bif Nat.ble i 9284 then .order 16 17 3
 else (bif Nat.ble i 9285 then .order 16 17 4
 else .order 16 17 4))
 else (bif Nat.ble i 9287 then .order 16 17 4
 else (bif Nat.ble i 9288 then .order 16 17 4
 else .order 16 17 5)))
 else (bif Nat.ble i 9292 then (bif Nat.ble i 9290 then .order 16 17 5
 else (bif Nat.ble i 9291 then .order 16 17 6
 else .order 16 17 8))
 else (bif Nat.ble i 9293 then .order 17 18 0
 else (bif Nat.ble i 9294 then .order 17 18 1
 else .order 17 18 2))))))

private def why1104 (i : Nat) : Reason :=
 (bif Nat.ble i 9319 then (bif Nat.ble i 9307 then (bif Nat.ble i 9301 then (bif Nat.ble i 9298 then (bif Nat.ble i 9296 then .order 17 18 2
 else (bif Nat.ble i 9297 then .order 17 18 3
 else .order 17 18 3))
 else (bif Nat.ble i 9299 then .order 17 18 3
 else (bif Nat.ble i 9300 then .order 17 18 4
 else .order 17 18 4)))
 else (bif Nat.ble i 9304 then (bif Nat.ble i 9302 then .order 17 18 4
 else (bif Nat.ble i 9303 then .order 17 18 6
 else .order 17 18 6))
 else (bif Nat.ble i 9305 then .order 19 20 0
 else (bif Nat.ble i 9306 then .order 19 20 1
 else .order 19 20 2))))
 else (bif Nat.ble i 9313 then (bif Nat.ble i 9310 then (bif Nat.ble i 9308 then .order 19 20 2
 else (bif Nat.ble i 9309 then .order 19 20 3
 else .order 19 20 3))
 else (bif Nat.ble i 9311 then .order 19 20 3
 else (bif Nat.ble i 9312 then .order 19 20 4
 else .order 19 20 4)))
 else (bif Nat.ble i 9316 then (bif Nat.ble i 9314 then .order 19 20 4
 else (bif Nat.ble i 9315 then .order 19 20 4
 else .order 19 20 5))
 else (bif Nat.ble i 9317 then .order 19 20 5
 else (bif Nat.ble i 9318 then .order 19 20 5
 else .order 19 20 5)))))
 else (bif Nat.ble i 9331 then (bif Nat.ble i 9325 then (bif Nat.ble i 9322 then (bif Nat.ble i 9320 then .order 19 20 6
 else (bif Nat.ble i 9321 then .order 20 21 0
 else .order 20 21 1))
 else (bif Nat.ble i 9323 then .order 20 21 1
 else (bif Nat.ble i 9324 then .order 20 21 2
 else .order 20 21 2)))
 else (bif Nat.ble i 9328 then (bif Nat.ble i 9326 then .order 20 21 2
 else (bif Nat.ble i 9327 then .order 20 21 3
 else .order 20 21 3))
 else (bif Nat.ble i 9329 then .order 20 21 3
 else (bif Nat.ble i 9330 then .order 20 21 3
 else .order 20 21 4))))
 else (bif Nat.ble i 9337 then (bif Nat.ble i 9334 then (bif Nat.ble i 9332 then .order 20 21 4
 else (bif Nat.ble i 9333 then .order 20 21 4
 else .order 20 21 5))
 else (bif Nat.ble i 9335 then .order 21 22 0
 else (bif Nat.ble i 9336 then .order 21 22 1
 else .order 21 22 1)))
 else (bif Nat.ble i 9340 then (bif Nat.ble i 9338 then .order 21 22 2
 else (bif Nat.ble i 9339 then .order 21 22 2
 else .order 21 22 2))
 else (bif Nat.ble i 9341 then .order 21 22 3
 else (bif Nat.ble i 9342 then .order 21 22 3
 else .order 21 22 3))))))

private def why1152 (i : Nat) : Reason :=
 (bif Nat.ble i 9367 then (bif Nat.ble i 9355 then (bif Nat.ble i 9349 then (bif Nat.ble i 9346 then (bif Nat.ble i 9344 then .order 21 22 3
 else (bif Nat.ble i 9345 then .order 21 22 4
 else .order 21 22 4))
 else (bif Nat.ble i 9347 then .order 21 22 4
 else (bif Nat.ble i 9348 then .order 21 22 5
 else .order 21 22 5)))
 else (bif Nat.ble i 9352 then (bif Nat.ble i 9350 then .order 23 24 0
 else (bif Nat.ble i 9351 then .order 23 24 1
 else .order 23 24 2))
 else (bif Nat.ble i 9353 then .order 23 24 3
 else (bif Nat.ble i 9354 then .order 23 24 4
 else .order 23 24 4))))
 else (bif Nat.ble i 9361 then (bif Nat.ble i 9358 then (bif Nat.ble i 9356 then .order 23 24 5
 else (bif Nat.ble i 9357 then .order 24 25 0
 else .order 24 25 1))
 else (bif Nat.ble i 9359 then .order 24 25 1
 else (bif Nat.ble i 9360 then .order 24 25 2
 else .order 24 25 3)))
 else (bif Nat.ble i 9364 then (bif Nat.ble i 9362 then .order 25 26 0
 else (bif Nat.ble i 9363 then .order 25 26 1
 else .order 25 26 1))
 else (bif Nat.ble i 9365 then .order 25 26 2
 else (bif Nat.ble i 9366 then .order 25 26 2
 else .order 25 26 3)))))
 else (bif Nat.ble i 9379 then (bif Nat.ble i 9373 then (bif Nat.ble i 9370 then (bif Nat.ble i 9368 then .order 25 26 3
 else (bif Nat.ble i 9369 then .order 25 26 3
 else .order 25 26 3))
 else (bif Nat.ble i 9371 then .order 0 1 2
 else (bif Nat.ble i 9372 then .order 0 1 2
 else .order 0 1 3)))
 else (bif Nat.ble i 9376 then (bif Nat.ble i 9374 then .order 0 1 3
 else (bif Nat.ble i 9375 then .order 0 1 4
 else .order 0 1 4))
 else (bif Nat.ble i 9377 then .order 0 1 4
 else (bif Nat.ble i 9378 then .order 0 1 4
 else .order 0 1 5))))
 else (bif Nat.ble i 9385 then (bif Nat.ble i 9382 then (bif Nat.ble i 9380 then .order 0 1 5
 else (bif Nat.ble i 9381 then .order 0 1 5
 else .order 0 1 6))
 else (bif Nat.ble i 9383 then .order 0 1 6
 else (bif Nat.ble i 9384 then .order 0 1 6
 else .order 0 1 6)))
 else (bif Nat.ble i 9388 then (bif Nat.ble i 9386 then .order 0 1 6
 else (bif Nat.ble i 9387 then .order 0 1 6
 else .order 0 1 7))
 else (bif Nat.ble i 9389 then .order 0 1 7
 else (bif Nat.ble i 9390 then .order 0 1 7
 else .order 0 1 7))))))

private def why1200 (i : Nat) : Reason :=
 (bif Nat.ble i 9415 then (bif Nat.ble i 9403 then (bif Nat.ble i 9397 then (bif Nat.ble i 9394 then (bif Nat.ble i 9392 then .order 0 1 7
 else (bif Nat.ble i 9393 then .order 0 1 8
 else .order 0 1 8))
 else (bif Nat.ble i 9395 then .order 0 1 8
 else (bif Nat.ble i 9396 then .order 0 1 8
 else .order 0 1 8)))
 else (bif Nat.ble i 9400 then (bif Nat.ble i 9398 then .order 0 1 8
 else (bif Nat.ble i 9399 then .order 0 1 9
 else .order 0 1 10))
 else (bif Nat.ble i 9401 then .order 0 1 10
 else (bif Nat.ble i 9402 then .order 1 2 0
 else .order 1 2 0))))
 else (bif Nat.ble i 9409 then (bif Nat.ble i 9406 then (bif Nat.ble i 9404 then .order 1 2 3
 else (bif Nat.ble i 9405 then .order 1 2 3
 else .order 1 2 4))
 else (bif Nat.ble i 9407 then .order 1 2 4
 else (bif Nat.ble i 9408 then .order 1 2 4
 else .order 1 2 4)))
 else (bif Nat.ble i 9412 then (bif Nat.ble i 9410 then .order 1 2 5
 else (bif Nat.ble i 9411 then .order 1 2 5
 else .order 1 2 5))
 else (bif Nat.ble i 9413 then .order 1 2 5
 else (bif Nat.ble i 9414 then .order 1 2 5
 else .order 1 2 6)))))
 else (bif Nat.ble i 9427 then (bif Nat.ble i 9421 then (bif Nat.ble i 9418 then (bif Nat.ble i 9416 then .order 1 2 6
 else (bif Nat.ble i 9417 then .order 1 2 6
 else .order 1 2 6))
 else (bif Nat.ble i 9419 then .order 1 2 6
 else (bif Nat.ble i 9420 then .order 1 2 6
 else .order 1 2 6)))
 else (bif Nat.ble i 9424 then (bif Nat.ble i 9422 then .order 1 2 6
 else (bif Nat.ble i 9423 then .order 1 2 6
 else .order 1 2 6))
 else (bif Nat.ble i 9425 then .order 1 2 7
 else (bif Nat.ble i 9426 then .order 1 2 7
 else .order 1 2 7))))
 else (bif Nat.ble i 9433 then (bif Nat.ble i 9430 then (bif Nat.ble i 9428 then .order 1 2 7
 else (bif Nat.ble i 9429 then .order 1 2 7
 else .order 1 2 7))
 else (bif Nat.ble i 9431 then .order 1 2 7
 else (bif Nat.ble i 9432 then .order 1 2 7
 else .order 1 2 7)))
 else (bif Nat.ble i 9436 then (bif Nat.ble i 9434 then .order 1 2 8
 else (bif Nat.ble i 9435 then .order 1 2 8
 else .order 1 2 8))
 else (bif Nat.ble i 9437 then .order 1 2 8
 else (bif Nat.ble i 9438 then .order 1 2 8
 else .order 1 2 9))))))

private def why1248 (i : Nat) : Reason :=
 (bif Nat.ble i 9463 then (bif Nat.ble i 9451 then (bif Nat.ble i 9445 then (bif Nat.ble i 9442 then (bif Nat.ble i 9440 then .order 1 2 9
 else (bif Nat.ble i 9441 then .order 1 2 9
 else .order 1 2 9))
 else (bif Nat.ble i 9443 then .order 1 2 10
 else (bif Nat.ble i 9444 then .order 2 3 0
 else .order 2 3 0)))
 else (bif Nat.ble i 9448 then (bif Nat.ble i 9446 then .order 2 3 1
 else (bif Nat.ble i 9447 then .order 2 3 1
 else .order 2 3 1))
 else (bif Nat.ble i 9449 then .order 2 3 1
 else (bif Nat.ble i 9450 then .order 2 3 4
 else .order 2 3 4))))
 else (bif Nat.ble i 9457 then (bif Nat.ble i 9454 then (bif Nat.ble i 9452 then .order 2 3 4
 else (bif Nat.ble i 9453 then .order 2 3 5
 else .order 2 3 5))
 else (bif Nat.ble i 9455 then .order 2 3 5
 else (bif Nat.ble i 9456 then .order 2 3 5
 else .order 2 3 5)))
 else (bif Nat.ble i 9460 then (bif Nat.ble i 9458 then .order 2 3 5
 else (bif Nat.ble i 9459 then .order 2 3 6
 else .order 2 3 6))
 else (bif Nat.ble i 9461 then .order 2 3 6
 else (bif Nat.ble i 9462 then .order 2 3 6
 else .order 2 3 6)))))
 else (bif Nat.ble i 9475 then (bif Nat.ble i 9469 then (bif Nat.ble i 9466 then (bif Nat.ble i 9464 then .order 2 3 6
 else (bif Nat.ble i 9465 then .order 2 3 7
 else .order 2 3 7))
 else (bif Nat.ble i 9467 then .order 2 3 7
 else (bif Nat.ble i 9468 then .order 2 3 7
 else .order 2 3 7)))
 else (bif Nat.ble i 9472 then (bif Nat.ble i 9470 then .order 2 3 7
 else (bif Nat.ble i 9471 then .order 2 3 7
 else .order 2 3 7))
 else (bif Nat.ble i 9473 then .order 2 3 7
 else (bif Nat.ble i 9474 then .order 2 3 7
 else .order 2 3 8))))
 else (bif Nat.ble i 9481 then (bif Nat.ble i 9478 then (bif Nat.ble i 9476 then .order 2 3 8
 else (bif Nat.ble i 9477 then .order 2 3 8
 else .order 2 3 8))
 else (bif Nat.ble i 9479 then .order 2 3 8
 else (bif Nat.ble i 9480 then .order 2 3 8
 else .order 2 3 8)))
 else (bif Nat.ble i 9484 then (bif Nat.ble i 9482 then .order 2 3 8
 else (bif Nat.ble i 9483 then .order 2 3 8
 else .order 2 3 8))
 else (bif Nat.ble i 9485 then .order 2 3 9
 else (bif Nat.ble i 9486 then .order 2 3 9
 else .order 2 3 9))))))

private def why1296 (i : Nat) : Reason :=
 (bif Nat.ble i 9511 then (bif Nat.ble i 9499 then (bif Nat.ble i 9493 then (bif Nat.ble i 9490 then (bif Nat.ble i 9488 then .order 2 3 9
 else (bif Nat.ble i 9489 then .order 2 3 9
 else .order 2 3 9))
 else (bif Nat.ble i 9491 then .order 2 3 9
 else (bif Nat.ble i 9492 then .order 2 3 9
 else .order 2 3 9)))
 else (bif Nat.ble i 9496 then (bif Nat.ble i 9494 then .order 3 4 0
 else (bif Nat.ble i 9495 then .order 3 4 0
 else .order 3 4 1))
 else (bif Nat.ble i 9497 then .order 3 4 1
 else (bif Nat.ble i 9498 then .order 3 4 1
 else .order 3 4 2))))
 else (bif Nat.ble i 9505 then (bif Nat.ble i 9502 then (bif Nat.ble i 9500 then .order 3 4 2
 else (bif Nat.ble i 9501 then .order 3 4 2
 else .order 3 4 2))
 else (bif Nat.ble i 9503 then .order 3 4 2
 else (bif Nat.ble i 9504 then .order 3 4 2
 else .order 3 4 5)))
 else (bif Nat.ble i 9508 then (bif Nat.ble i 9506 then .order 3 4 5
 else (bif Nat.ble i 9507 then .order 3 4 5
 else .order 3 4 5))
 else (bif Nat.ble i 9509 then .order 3 4 5
 else (bif Nat.ble i 9510 then .order 3 4 5
 else .order 3 4 6)))))
 else (bif Nat.ble i 9523 then (bif Nat.ble i 9517 then (bif Nat.ble i 9514 then (bif Nat.ble i 9512 then .order 3 4 6
 else (bif Nat.ble i 9513 then .order 3 4 6
 else .order 3 4 6))
 else (bif Nat.ble i 9515 then .order 3 4 6
 else (bif Nat.ble i 9516 then .order 3 4 6
 else .order 3 4 6)))
 else (bif Nat.ble i 9520 then (bif Nat.ble i 9518 then .order 3 4 7
 else (bif Nat.ble i 9519 then .order 3 4 7
 else .order 3 4 7))
 else (bif Nat.ble i 9521 then .order 3 4 7
 else (bif Nat.ble i 9522 then .order 3 4 7
 else .order 3 4 8))))
 else (bif Nat.ble i 9529 then (bif Nat.ble i 9526 then (bif Nat.ble i 9524 then .order 3 4 8
 else (bif Nat.ble i 9525 then .order 3 4 8
 else .order 3 4 8))
 else (bif Nat.ble i 9527 then .order 3 4 8
 else (bif Nat.ble i 9528 then .order 3 4 8
 else .order 3 4 9)))
 else (bif Nat.ble i 9532 then (bif Nat.ble i 9530 then .order 3 4 9
 else (bif Nat.ble i 9531 then .order 3 4 9
 else .order 4 5 0))
 else (bif Nat.ble i 9533 then .order 4 5 0
 else (bif Nat.ble i 9534 then .order 4 5 0
 else .order 4 5 1))))))

private def why1344 (i : Nat) : Reason :=
 (bif Nat.ble i 9559 then (bif Nat.ble i 9547 then (bif Nat.ble i 9541 then (bif Nat.ble i 9538 then (bif Nat.ble i 9536 then .order 4 5 1
 else (bif Nat.ble i 9537 then .order 4 5 1
 else .order 4 5 1))
 else (bif Nat.ble i 9539 then .order 4 5 1
 else (bif Nat.ble i 9540 then .order 4 5 2
 else .order 4 5 2)))
 else (bif Nat.ble i 9544 then (bif Nat.ble i 9542 then .order 4 5 2
 else (bif Nat.ble i 9543 then .order 4 5 2
 else .order 4 5 2))
 else (bif Nat.ble i 9545 then .order 4 5 2
 else (bif Nat.ble i 9546 then .order 4 5 2
 else .order 4 5 3))))
 else (bif Nat.ble i 9553 then (bif Nat.ble i 9550 then (bif Nat.ble i 9548 then .order 4 5 3
 else (bif Nat.ble i 9549 then .order 4 5 3
 else .order 4 5 3))
 else (bif Nat.ble i 9551 then .order 4 5 3
 else (bif Nat.ble i 9552 then .order 4 5 3
 else .order 4 5 3)))
 else (bif Nat.ble i 9556 then (bif Nat.ble i 9554 then .order 4 5 3
 else (bif Nat.ble i 9555 then .order 4 5 6
 else .order 4 5 6))
 else (bif Nat.ble i 9557 then .order 4 5 6
 else (bif Nat.ble i 9558 then .order 4 5 6
 else .order 4 5 6)))))
 else (bif Nat.ble i 9571 then (bif Nat.ble i 9565 then (bif Nat.ble i 9562 then (bif Nat.ble i 9560 then .order 4 5 6
 else (bif Nat.ble i 9561 then .order 4 5 6
 else .order 4 5 6))
 else (bif Nat.ble i 9563 then .order 4 5 6
 else (bif Nat.ble i 9564 then .order 4 5 7
 else .order 4 5 7)))
 else (bif Nat.ble i 9568 then (bif Nat.ble i 9566 then .order 4 5 7
 else (bif Nat.ble i 9567 then .order 4 5 7
 else .order 4 5 7))
 else (bif Nat.ble i 9569 then .order 4 5 7
 else (bif Nat.ble i 9570 then .order 4 5 7
 else .order 4 5 8))))
 else (bif Nat.ble i 9577 then (bif Nat.ble i 9574 then (bif Nat.ble i 9572 then .order 4 5 8
 else (bif Nat.ble i 9573 then .order 4 5 8
 else .order 4 5 8))
 else (bif Nat.ble i 9575 then .order 4 5 8
 else (bif Nat.ble i 9576 then .order 4 5 8
 else .order 4 5 8)))
 else (bif Nat.ble i 9580 then (bif Nat.ble i 9578 then .order 4 5 8
 else (bif Nat.ble i 9579 then .order 4 5 8
 else .order 4 5 9))
 else (bif Nat.ble i 9581 then .order 4 5 9
 else (bif Nat.ble i 9582 then .order 4 5 9
 else .order 5 6 0))))))

private def why1392 (i : Nat) : Reason :=
 (bif Nat.ble i 9607 then (bif Nat.ble i 9595 then (bif Nat.ble i 9589 then (bif Nat.ble i 9586 then (bif Nat.ble i 9584 then .order 5 6 0
 else (bif Nat.ble i 9585 then .order 5 6 0
 else .order 5 6 1))
 else (bif Nat.ble i 9587 then .order 5 6 1
 else (bif Nat.ble i 9588 then .order 5 6 1
 else .order 5 6 1)))
 else (bif Nat.ble i 9592 then (bif Nat.ble i 9590 then .order 5 6 1
 else (bif Nat.ble i 9591 then .order 5 6 2
 else .order 5 6 2))
 else (bif Nat.ble i 9593 then .order 5 6 2
 else (bif Nat.ble i 9594 then .order 5 6 2
 else .order 5 6 3))))
 else (bif Nat.ble i 9601 then (bif Nat.ble i 9598 then (bif Nat.ble i 9596 then .order 5 6 3
 else (bif Nat.ble i 9597 then .order 5 6 3
 else .order 5 6 3))
 else (bif Nat.ble i 9599 then .order 5 6 3
 else (bif Nat.ble i 9600 then .order 5 6 3
 else .order 5 6 4)))
 else (bif Nat.ble i 9604 then (bif Nat.ble i 9602 then .order 5 6 4
 else (bif Nat.ble i 9603 then .order 5 6 4
 else .order 5 6 4))
 else (bif Nat.ble i 9605 then .order 5 6 4
 else (bif Nat.ble i 9606 then .order 5 6 4
 else .order 5 6 4)))))
 else (bif Nat.ble i 9619 then (bif Nat.ble i 9613 then (bif Nat.ble i 9610 then (bif Nat.ble i 9608 then .order 5 6 4
 else (bif Nat.ble i 9609 then .order 5 6 4
 else .order 5 6 4))
 else (bif Nat.ble i 9611 then .order 5 6 4
 else (bif Nat.ble i 9612 then .order 5 6 7
 else .order 5 6 7)))
 else (bif Nat.ble i 9616 then (bif Nat.ble i 9614 then .order 5 6 7
 else (bif Nat.ble i 9615 then .order 5 6 7
 else .order 5 6 7))
 else (bif Nat.ble i 9617 then .order 5 6 7
 else (bif Nat.ble i 9618 then .order 5 6 7
 else .order 5 6 8))))
 else (bif Nat.ble i 9625 then (bif Nat.ble i 9622 then (bif Nat.ble i 9620 then .order 5 6 8
 else (bif Nat.ble i 9621 then .order 5 6 8
 else .order 5 6 8))
 else (bif Nat.ble i 9623 then .order 5 6 8
 else (bif Nat.ble i 9624 then .order 5 6 8
 else .order 5 6 8)))
 else (bif Nat.ble i 9628 then (bif Nat.ble i 9626 then .order 5 6 9
 else (bif Nat.ble i 9627 then .order 5 6 9
 else .order 5 6 9))
 else (bif Nat.ble i 9629 then .order 5 6 9
 else (bif Nat.ble i 9630 then .order 6 7 0
 else .order 6 7 0))))))

private def why1440 (i : Nat) : Reason :=
 (bif Nat.ble i 9655 then (bif Nat.ble i 9643 then (bif Nat.ble i 9637 then (bif Nat.ble i 9634 then (bif Nat.ble i 9632 then .order 6 7 0
 else (bif Nat.ble i 9633 then .order 6 7 1
 else .order 6 7 1))
 else (bif Nat.ble i 9635 then .order 6 7 1
 else (bif Nat.ble i 9636 then .order 6 7 2
 else .order 6 7 2)))
 else (bif Nat.ble i 9640 then (bif Nat.ble i 9638 then .order 6 7 2
 else (bif Nat.ble i 9639 then .order 6 7 2
 else .order 6 7 2))
 else (bif Nat.ble i 9641 then .order 6 7 2
 else (bif Nat.ble i 9642 then .order 6 7 3
 else .order 6 7 3))))
 else (bif Nat.ble i 9649 then (bif Nat.ble i 9646 then (bif Nat.ble i 9644 then .order 6 7 3
 else (bif Nat.ble i 9645 then .order 6 7 3
 else .order 6 7 3))
 else (bif Nat.ble i 9647 then .order 6 7 3
 else (bif Nat.ble i 9648 then .order 6 7 3
 else .order 6 7 3)))
 else (bif Nat.ble i 9652 then (bif Nat.ble i 9650 then .order 6 7 4
 else (bif Nat.ble i 9651 then .order 6 7 4
 else .order 6 7 4))
 else (bif Nat.ble i 9653 then .order 6 7 4
 else (bif Nat.ble i 9654 then .order 6 7 4
 else .order 6 7 4)))))
 else (bif Nat.ble i 9667 then (bif Nat.ble i 9661 then (bif Nat.ble i 9658 then (bif Nat.ble i 9656 then .order 6 7 4
 else (bif Nat.ble i 9657 then .order 6 7 4
 else .order 6 7 4))
 else (bif Nat.ble i 9659 then .order 6 7 5
 else (bif Nat.ble i 9660 then .order 6 7 5
 else .order 6 7 5)))
 else (bif Nat.ble i 9664 then (bif Nat.ble i 9662 then .order 6 7 5
 else (bif Nat.ble i 9663 then .order 6 7 5
 else .order 6 7 5))
 else (bif Nat.ble i 9665 then .order 6 7 5
 else (bif Nat.ble i 9666 then .order 6 7 5
 else .order 6 7 8))))
 else (bif Nat.ble i 9673 then (bif Nat.ble i 9670 then (bif Nat.ble i 9668 then .order 6 7 8
 else (bif Nat.ble i 9669 then .order 6 7 8
 else .order 6 7 8))
 else (bif Nat.ble i 9671 then .order 6 7 8
 else (bif Nat.ble i 9672 then .order 6 7 8
 else .order 6 7 9)))
 else (bif Nat.ble i 9676 then (bif Nat.ble i 9674 then .order 7 8 0
 else (bif Nat.ble i 9675 then .order 7 8 0
 else .order 7 8 0))
 else (bif Nat.ble i 9677 then .order 7 8 1
 else (bif Nat.ble i 9678 then .order 7 8 1
 else .order 7 8 1))))))

private def why1488 (i : Nat) : Reason :=
 (bif Nat.ble i 9703 then (bif Nat.ble i 9691 then (bif Nat.ble i 9685 then (bif Nat.ble i 9682 then (bif Nat.ble i 9680 then .order 7 8 2
 else (bif Nat.ble i 9681 then .order 7 8 2
 else .order 7 8 2))
 else (bif Nat.ble i 9683 then .order 7 8 2
 else (bif Nat.ble i 9684 then .order 7 8 2
 else .order 7 8 2)))
 else (bif Nat.ble i 9688 then (bif Nat.ble i 9686 then .order 7 8 2
 else (bif Nat.ble i 9687 then .order 7 8 3
 else .order 7 8 3))
 else (bif Nat.ble i 9689 then .order 7 8 3
 else (bif Nat.ble i 9690 then .order 7 8 3
 else .order 7 8 3))))
 else (bif Nat.ble i 9697 then (bif Nat.ble i 9694 then (bif Nat.ble i 9692 then .order 7 8 3
 else (bif Nat.ble i 9693 then .order 7 8 3
 else .order 7 8 3))
 else (bif Nat.ble i 9695 then .order 7 8 3
 else (bif Nat.ble i 9696 then .order 7 8 3
 else .order 7 8 4)))
 else (bif Nat.ble i 9700 then (bif Nat.ble i 9698 then .order 7 8 4
 else (bif Nat.ble i 9699 then .order 7 8 4
 else .order 7 8 4))
 else (bif Nat.ble i 9701 then .order 7 8 4
 else (bif Nat.ble i 9702 then .order 7 8 4
 else .order 7 8 5)))))
 else (bif Nat.ble i 9715 then (bif Nat.ble i 9709 then (bif Nat.ble i 9706 then (bif Nat.ble i 9704 then .order 7 8 5
 else (bif Nat.ble i 9705 then .order 7 8 5
 else .order 7 8 5))
 else (bif Nat.ble i 9707 then .order 7 8 5
 else (bif Nat.ble i 9708 then .order 7 8 5
 else .order 7 8 6)))
 else (bif Nat.ble i 9712 then (bif Nat.ble i 9710 then .order 7 8 6
 else (bif Nat.ble i 9711 then .order 7 8 6
 else .order 7 8 6))
 else (bif Nat.ble i 9713 then .order 7 8 6
 else (bif Nat.ble i 9714 then .order 7 8 9
 else .order 8 9 0))))
 else (bif Nat.ble i 9721 then (bif Nat.ble i 9718 then (bif Nat.ble i 9716 then .order 8 9 0
 else (bif Nat.ble i 9717 then .order 8 9 0
 else .order 8 9 1))
 else (bif Nat.ble i 9719 then .order 8 9 1
 else (bif Nat.ble i 9720 then .order 8 9 1
 else .order 8 9 1)))
 else (bif Nat.ble i 9724 then (bif Nat.ble i 9722 then .order 8 9 1
 else (bif Nat.ble i 9723 then .order 8 9 2
 else .order 8 9 2))
 else (bif Nat.ble i 9725 then .order 8 9 2
 else (bif Nat.ble i 9726 then .order 8 9 2
 else .order 8 9 2))))))

private def why1536 (i : Nat) : Reason :=
 (bif Nat.ble i 9751 then (bif Nat.ble i 9739 then (bif Nat.ble i 9733 then (bif Nat.ble i 9730 then (bif Nat.ble i 9728 then .order 8 9 2
 else (bif Nat.ble i 9729 then .order 8 9 3
 else .order 8 9 3))
 else (bif Nat.ble i 9731 then .order 8 9 3
 else (bif Nat.ble i 9732 then .order 8 9 3
 else .order 8 9 3)))
 else (bif Nat.ble i 9736 then (bif Nat.ble i 9734 then .order 8 9 3
 else (bif Nat.ble i 9735 then .order 8 9 3
 else .order 8 9 3))
 else (bif Nat.ble i 9737 then .order 8 9 3
 else (bif Nat.ble i 9738 then .order 8 9 3
 else .order 8 9 3))))
 else (bif Nat.ble i 9745 then (bif Nat.ble i 9742 then (bif Nat.ble i 9740 then .order 8 9 4
 else (bif Nat.ble i 9741 then .order 8 9 4
 else .order 8 9 4))
 else (bif Nat.ble i 9743 then .order 8 9 4
 else (bif Nat.ble i 9744 then .order 8 9 4
 else .order 8 9 4)))
 else (bif Nat.ble i 9748 then (bif Nat.ble i 9746 then .order 8 9 5
 else (bif Nat.ble i 9747 then .order 8 9 5
 else .order 8 9 5))
 else (bif Nat.ble i 9749 then .order 8 9 5
 else (bif Nat.ble i 9750 then .order 8 9 5
 else .order 8 9 5)))))
 else (bif Nat.ble i 9763 then (bif Nat.ble i 9757 then (bif Nat.ble i 9754 then (bif Nat.ble i 9752 then .order 8 9 5
 else (bif Nat.ble i 9753 then .order 8 9 5
 else .order 8 9 6))
 else (bif Nat.ble i 9755 then .order 8 9 6
 else (bif Nat.ble i 9756 then .order 9 10 0
 else .order 9 10 0)))
 else (bif Nat.ble i 9760 then (bif Nat.ble i 9758 then .order 9 10 0
 else (bif Nat.ble i 9759 then .order 9 10 1
 else .order 9 10 1))
 else (bif Nat.ble i 9761 then .order 9 10 1
 else (bif Nat.ble i 9762 then .order 9 10 1
 else .order 9 10 2))))
 else (bif Nat.ble i 9769 then (bif Nat.ble i 9766 then (bif Nat.ble i 9764 then .order 9 10 2
 else (bif Nat.ble i 9765 then .order 9 10 2
 else .order 9 10 2))
 else (bif Nat.ble i 9767 then .order 9 10 2
 else (bif Nat.ble i 9768 then .order 9 10 2
 else .order 9 10 2)))
 else (bif Nat.ble i 9772 then (bif Nat.ble i 9770 then .order 9 10 3
 else (bif Nat.ble i 9771 then .order 9 10 3
 else .order 9 10 3))
 else (bif Nat.ble i 9773 then .order 9 10 3
 else (bif Nat.ble i 9774 then .order 9 10 3
 else .order 9 10 3))))))

private def why1584 (i : Nat) : Reason :=
 (bif Nat.ble i 9799 then (bif Nat.ble i 9787 then (bif Nat.ble i 9781 then (bif Nat.ble i 9778 then (bif Nat.ble i 9776 then .order 9 10 3
 else (bif Nat.ble i 9777 then .order 9 10 3
 else .order 9 10 4))
 else (bif Nat.ble i 9779 then .order 9 10 4
 else (bif Nat.ble i 9780 then .order 9 10 4
 else .order 9 10 4)))
 else (bif Nat.ble i 9784 then (bif Nat.ble i 9782 then .order 9 10 4
 else (bif Nat.ble i 9783 then .order 9 10 4
 else .order 9 10 4))
 else (bif Nat.ble i 9785 then .order 9 10 5
 else (bif Nat.ble i 9786 then .order 9 10 5
 else .order 9 10 5))))
 else (bif Nat.ble i 9793 then (bif Nat.ble i 9790 then (bif Nat.ble i 9788 then .order 9 10 5
 else (bif Nat.ble i 9789 then .order 9 10 5
 else .order 9 10 5))
 else (bif Nat.ble i 9791 then .order 9 10 5
 else (bif Nat.ble i 9792 then .order 9 10 6
 else .order 9 10 6)))
 else (bif Nat.ble i 9796 then (bif Nat.ble i 9794 then .order 9 10 6
 else (bif Nat.ble i 9795 then .order 9 10 6
 else .order 9 10 7))
 else (bif Nat.ble i 9797 then .order 9 10 7
 else (bif Nat.ble i 9798 then .order 27 28 0
 else .order 27 28 1)))))
 else (bif Nat.ble i 9811 then (bif Nat.ble i 9805 then (bif Nat.ble i 9802 then (bif Nat.ble i 9800 then .order 27 28 2
 else (bif Nat.ble i 9801 then .order 27 28 2
 else .order 27 28 3))
 else (bif Nat.ble i 9803 then .order 27 28 3
 else (bif Nat.ble i 9804 then .order 27 28 3
 else .order 27 28 4)))
 else (bif Nat.ble i 9808 then (bif Nat.ble i 9806 then .order 27 28 4
 else (bif Nat.ble i 9807 then .order 27 28 4
 else .order 27 28 4))
 else (bif Nat.ble i 9809 then .order 27 28 4
 else (bif Nat.ble i 9810 then .order 27 28 5
 else .order 27 28 5))))
 else (bif Nat.ble i 9817 then (bif Nat.ble i 9814 then (bif Nat.ble i 9812 then .order 27 28 5
 else (bif Nat.ble i 9813 then .order 27 28 5
 else .order 27 28 5))
 else (bif Nat.ble i 9815 then .order 27 28 5
 else (bif Nat.ble i 9816 then .order 27 28 5
 else .order 27 28 6)))
 else (bif Nat.ble i 9820 then (bif Nat.ble i 9818 then .order 27 28 6
 else (bif Nat.ble i 9819 then .order 27 28 6
 else .order 27 28 6))
 else (bif Nat.ble i 9821 then .order 27 28 6
 else (bif Nat.ble i 9822 then .order 27 28 6
 else .order 27 28 7))))))

private def why1632 (i : Nat) : Reason :=
 (bif Nat.ble i 9836 then (bif Nat.ble i 9829 then (bif Nat.ble i 9826 then (bif Nat.ble i 9824 then .order 27 28 7
 else (bif Nat.ble i 9825 then .order 28 29 0
 else .order 28 29 1))
 else (bif Nat.ble i 9827 then .order 28 29 2
 else (bif Nat.ble i 9828 then .order 28 29 2
 else .order 28 29 3)))
 else (bif Nat.ble i 9832 then (bif Nat.ble i 9830 then .order 28 29 3
 else (bif Nat.ble i 9831 then .order 28 29 3
 else .order 28 29 4))
 else (bif Nat.ble i 9834 then (bif Nat.ble i 9833 then .order 28 29 4
 else .order 29 30 0)
 else (bif Nat.ble i 9835 then .order 29 30 1
 else .order 29 30 1))))
 else (bif Nat.ble i 9842 then (bif Nat.ble i 9839 then (bif Nat.ble i 9837 then .order 29 30 2
 else (bif Nat.ble i 9838 then .order 29 30 2
 else .order 29 30 2))
 else (bif Nat.ble i 9840 then .order 29 30 3
 else (bif Nat.ble i 9841 then .order 29 30 4
 else .order 29 30 4)))
 else (bif Nat.ble i 9845 then (bif Nat.ble i 9843 then .order 29 30 5
 else (bif Nat.ble i 9844 then .order 29 30 5
 else .order 29 30 6))
 else (bif Nat.ble i 9847 then (bif Nat.ble i 9846 then .order 29 30 6
 else .order 29 30 7)
 else (bif Nat.ble i 9848 then .order 29 30 7
 else .order 29 30 7)))))

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 9007 then (bif Nat.ble i 8575 then (bif Nat.ble i 8383 then (bif Nat.ble i 8287 then (bif Nat.ble i 8239 then why0 i
 else why48 i)
 else (bif Nat.ble i 8335 then why96 i
 else why144 i))
 else (bif Nat.ble i 8479 then (bif Nat.ble i 8431 then why192 i
 else why240 i)
 else (bif Nat.ble i 8527 then why288 i
 else why336 i)))
 else (bif Nat.ble i 8767 then (bif Nat.ble i 8671 then (bif Nat.ble i 8623 then why384 i
 else why432 i)
 else (bif Nat.ble i 8719 then why480 i
 else why528 i))
 else (bif Nat.ble i 8863 then (bif Nat.ble i 8815 then why576 i
 else why624 i)
 else (bif Nat.ble i 8911 then why672 i
 else (bif Nat.ble i 8959 then why720 i
 else why768 i)))))
 else (bif Nat.ble i 9439 then (bif Nat.ble i 9199 then (bif Nat.ble i 9103 then (bif Nat.ble i 9055 then why816 i
 else why864 i)
 else (bif Nat.ble i 9151 then why912 i
 else why960 i))
 else (bif Nat.ble i 9295 then (bif Nat.ble i 9247 then why1008 i
 else why1056 i)
 else (bif Nat.ble i 9343 then why1104 i
 else (bif Nat.ble i 9391 then why1152 i
 else why1200 i))))
 else (bif Nat.ble i 9631 then (bif Nat.ble i 9535 then (bif Nat.ble i 9487 then why1248 i
 else why1296 i)
 else (bif Nat.ble i 9583 then why1344 i
 else why1392 i))
 else (bif Nat.ble i 9727 then (bif Nat.ble i 9679 then why1440 i
 else why1488 i)
 else (bif Nat.ble i 9775 then why1536 i
 else (bif Nat.ble i 9823 then why1584 i
 else why1632 i))))))

private def step (i : Nat) : Bool := legal (fact i) (why i)
private theorem stepOk8192 : interval step 8192 8224 = true := by decide +kernel
private theorem stepOk8224 : interval step 8224 8256 = true := by decide +kernel
private theorem stepOk8256 : interval step 8256 8288 = true := by decide +kernel
private theorem stepOk8288 : interval step 8288 8320 = true := by decide +kernel
private theorem stepOk8320 : interval step 8320 8352 = true := by decide +kernel
private theorem stepOk8352 : interval step 8352 8384 = true := by decide +kernel
private theorem stepOk8384 : interval step 8384 8416 = true := by decide +kernel
private theorem stepOk8416 : interval step 8416 8448 = true := by decide +kernel
private theorem stepOk8448 : interval step 8448 8480 = true := by decide +kernel
private theorem stepOk8480 : interval step 8480 8512 = true := by decide +kernel
private theorem stepOk8512 : interval step 8512 8544 = true := by decide +kernel
private theorem stepOk8544 : interval step 8544 8576 = true := by decide +kernel
private theorem stepOk8576 : interval step 8576 8608 = true := by decide +kernel
private theorem stepOk8608 : interval step 8608 8640 = true := by decide +kernel
private theorem stepOk8640 : interval step 8640 8672 = true := by decide +kernel
private theorem stepOk8672 : interval step 8672 8704 = true := by decide +kernel
private theorem stepOk8704 : interval step 8704 8736 = true := by decide +kernel
private theorem stepOk8736 : interval step 8736 8768 = true := by decide +kernel
private theorem stepOk8768 : interval step 8768 8800 = true := by decide +kernel
private theorem stepOk8800 : interval step 8800 8832 = true := by decide +kernel
private theorem stepOk8832 : interval step 8832 8864 = true := by decide +kernel
private theorem stepOk8864 : interval step 8864 8896 = true := by decide +kernel
private theorem stepOk8896 : interval step 8896 8928 = true := by decide +kernel
private theorem stepOk8928 : interval step 8928 8960 = true := by decide +kernel
private theorem stepOk8960 : interval step 8960 8992 = true := by decide +kernel
private theorem stepOk8992 : interval step 8992 9024 = true := by decide +kernel
private theorem stepOk9024 : interval step 9024 9056 = true := by decide +kernel
private theorem stepOk9056 : interval step 9056 9088 = true := by decide +kernel
private theorem stepOk9088 : interval step 9088 9120 = true := by decide +kernel
private theorem stepOk9120 : interval step 9120 9152 = true := by decide +kernel
private theorem stepOk9152 : interval step 9152 9184 = true := by decide +kernel
private theorem stepOk9184 : interval step 9184 9216 = true := by decide +kernel
private theorem stepOk9216 : interval step 9216 9248 = true := by decide +kernel
private theorem stepOk9248 : interval step 9248 9280 = true := by decide +kernel
private theorem stepOk9280 : interval step 9280 9312 = true := by decide +kernel
private theorem stepOk9312 : interval step 9312 9344 = true := by decide +kernel
private theorem stepOk9344 : interval step 9344 9376 = true := by decide +kernel
private theorem stepOk9376 : interval step 9376 9408 = true := by decide +kernel
private theorem stepOk9408 : interval step 9408 9440 = true := by decide +kernel
private theorem stepOk9440 : interval step 9440 9472 = true := by decide +kernel
private theorem stepOk9472 : interval step 9472 9504 = true := by decide +kernel
private theorem stepOk9504 : interval step 9504 9536 = true := by decide +kernel
private theorem stepOk9536 : interval step 9536 9568 = true := by decide +kernel
private theorem stepOk9568 : interval step 9568 9600 = true := by decide +kernel
private theorem stepOk9600 : interval step 9600 9632 = true := by decide +kernel
private theorem stepOk9632 : interval step 9632 9664 = true := by decide +kernel
private theorem stepOk9664 : interval step 9664 9696 = true := by decide +kernel
private theorem stepOk9696 : interval step 9696 9728 = true := by decide +kernel
private theorem stepOk9728 : interval step 9728 9760 = true := by decide +kernel
private theorem stepOk9760 : interval step 9760 9792 = true := by decide +kernel
private theorem stepOk9792 : interval step 9792 9824 = true := by decide +kernel
private theorem stepOk9824 : interval step 9824 9850 = true := by decide +kernel
private theorem stepAll : interval step 8192 9850 = true :=
  (intervals (intervals (intervals (intervals (intervals stepOk8192 (intervals stepOk8224 stepOk8256)) (intervals stepOk8288 (intervals stepOk8320 stepOk8352))) (intervals (intervals stepOk8384 (intervals stepOk8416 stepOk8448)) (intervals (intervals stepOk8480 stepOk8512) (intervals stepOk8544 stepOk8576)))) (intervals (intervals (intervals stepOk8608 (intervals stepOk8640 stepOk8672)) (intervals stepOk8704 (intervals stepOk8736 stepOk8768))) (intervals (intervals stepOk8800 (intervals stepOk8832 stepOk8864)) (intervals (intervals stepOk8896 stepOk8928) (intervals stepOk8960 stepOk8992))))) (intervals (intervals (intervals (intervals stepOk9024 (intervals stepOk9056 stepOk9088)) (intervals stepOk9120 (intervals stepOk9152 stepOk9184))) (intervals (intervals stepOk9216 (intervals stepOk9248 stepOk9280)) (intervals (intervals stepOk9312 stepOk9344) (intervals stepOk9376 stepOk9408)))) (intervals (intervals (intervals stepOk9440 (intervals stepOk9472 stepOk9504)) (intervals stepOk9536 (intervals stepOk9568 stepOk9600))) (intervals (intervals stepOk9632 (intervals stepOk9664 stepOk9696)) (intervals (intervals stepOk9728 stepOk9760) (intervals stepOk9792 stepOk9824))))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 8192 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 9850 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 8192
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Pair.Data.Input4
