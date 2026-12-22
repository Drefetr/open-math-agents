import order67_lean.master.PrivPairCheck
import order67_lean.master.PrivPairData

/-! Graph constraints justifying clauses 4096 to 6143. -/
namespace Erdos151.Order67.Master.Priv.Pair.Data.Input2
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 4119 then (bif Nat.ble i 4107 then (bif Nat.ble i 4101 then (bif Nat.ble i 4098 then (bif Nat.ble i 4096 then .alpha [1] [3, 5, 8, 15, 17, 18]
 else (bif Nat.ble i 4097 then .alpha [1] [3, 5, 8, 16, 17, 18]
 else .alpha [1] [3, 5, 9, 10, 16, 17]))
 else (bif Nat.ble i 4099 then .alpha [1] [3, 5, 9, 10, 16, 18]
 else (bif Nat.ble i 4100 then .alpha [1] [3, 5, 9, 10, 17, 18]
 else .alpha [1] [3, 5, 9, 15, 16, 18])))
 else (bif Nat.ble i 4104 then (bif Nat.ble i 4102 then .alpha [1] [3, 5, 9, 15, 17, 18]
 else (bif Nat.ble i 4103 then .alpha [1] [3, 5, 10, 15, 16, 18]
 else .alpha [1] [3, 5, 10, 15, 17, 18]))
 else (bif Nat.ble i 4105 then .alpha [1] [3, 5, 10, 16, 17, 18]
 else (bif Nat.ble i 4106 then .alpha [1] [3, 6, 7, 8, 15, 16]
 else .alpha [1] [3, 6, 7, 8, 15, 17]))))
 else (bif Nat.ble i 4113 then (bif Nat.ble i 4110 then (bif Nat.ble i 4108 then .alpha [1] [3, 6, 7, 8, 15, 18]
 else (bif Nat.ble i 4109 then .alpha [1] [3, 6, 7, 8, 16, 18]
 else .alpha [1] [3, 6, 7, 8, 17, 18]))
 else (bif Nat.ble i 4111 then .alpha [1] [3, 6, 7, 9, 15, 17]
 else (bif Nat.ble i 4112 then .alpha [1] [3, 6, 7, 9, 15, 18]
 else .alpha [1] [3, 6, 7, 9, 16, 17])))
 else (bif Nat.ble i 4116 then (bif Nat.ble i 4114 then .alpha [1] [3, 6, 7, 9, 16, 18]
 else (bif Nat.ble i 4115 then .alpha [1] [3, 6, 7, 9, 17, 18]
 else .alpha [1] [3, 6, 7, 10, 16, 18]))
 else (bif Nat.ble i 4117 then .alpha [1] [3, 6, 7, 10, 17, 18]
 else (bif Nat.ble i 4118 then .alpha [1] [3, 6, 7, 15, 16, 18]
 else .alpha [1] [3, 6, 7, 15, 17, 18])))))
 else (bif Nat.ble i 4131 then (bif Nat.ble i 4125 then (bif Nat.ble i 4122 then (bif Nat.ble i 4120 then .alpha [1] [3, 6, 8, 9, 15, 17]
 else (bif Nat.ble i 4121 then .alpha [1] [3, 6, 8, 9, 15, 18]
 else .alpha [1] [3, 6, 8, 9, 16, 18]))
 else (bif Nat.ble i 4123 then .alpha [1] [3, 6, 8, 9, 17, 18]
 else (bif Nat.ble i 4124 then .alpha [1] [3, 6, 8, 10, 15, 18]
 else .alpha [1] [3, 6, 8, 10, 16, 18])))
 else (bif Nat.ble i 4128 then (bif Nat.ble i 4126 then .alpha [1] [3, 6, 8, 10, 17, 18]
 else (bif Nat.ble i 4127 then .alpha [1] [3, 6, 8, 15, 16, 18]
 else .alpha [1] [3, 6, 8, 15, 17, 18]))
 else (bif Nat.ble i 4129 then .alpha [1] [3, 6, 9, 10, 15, 17]
 else (bif Nat.ble i 4130 then .alpha [1] [3, 6, 9, 10, 15, 18]
 else .alpha [1] [3, 6, 9, 10, 16, 18]))))
 else (bif Nat.ble i 4137 then (bif Nat.ble i 4134 then (bif Nat.ble i 4132 then .alpha [1] [3, 6, 9, 15, 16, 18]
 else (bif Nat.ble i 4133 then .alpha [1] [3, 6, 9, 15, 17, 18]
 else .alpha [1] [3, 6, 10, 15, 16, 18]))
 else (bif Nat.ble i 4135 then .alpha [1] [3, 6, 10, 15, 17, 18]
 else (bif Nat.ble i 4136 then .alpha [1] [3, 6, 10, 16, 17, 18]
 else .alpha [1] [3, 7, 8, 9, 16, 18])))
 else (bif Nat.ble i 4140 then (bif Nat.ble i 4138 then .alpha [1] [3, 7, 8, 10, 17, 18]
 else (bif Nat.ble i 4139 then .alpha [1] [3, 7, 8, 15, 17, 18]
 else .alpha [1] [3, 7, 9, 10, 15, 17]))
 else (bif Nat.ble i 4141 then .alpha [1] [3, 7, 9, 10, 17, 18]
 else (bif Nat.ble i 4142 then .alpha [1] [3, 7, 9, 15, 17, 18]
 else .alpha [1] [3, 7, 10, 15, 17, 18]))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 4167 then (bif Nat.ble i 4155 then (bif Nat.ble i 4149 then (bif Nat.ble i 4146 then (bif Nat.ble i 4144 then .alpha [1] [3, 8, 9, 10, 17, 18]
 else (bif Nat.ble i 4145 then .alpha [1] [3, 8, 10, 16, 17, 18]
 else .alpha [1] [3, 9, 10, 15, 16, 18]))
 else (bif Nat.ble i 4147 then .alpha [1] [3, 9, 10, 15, 17, 18]
 else (bif Nat.ble i 4148 then .alpha [1] [3, 9, 10, 16, 17, 18]
 else .alpha [1] [4, 5, 6, 7, 16, 18])))
 else (bif Nat.ble i 4152 then (bif Nat.ble i 4150 then .alpha [1] [4, 5, 6, 7, 17, 18]
 else (bif Nat.ble i 4151 then .alpha [1] [4, 5, 6, 9, 16, 18]
 else .alpha [1] [4, 5, 6, 10, 15, 16]))
 else (bif Nat.ble i 4153 then .alpha [1] [4, 5, 6, 10, 15, 18]
 else (bif Nat.ble i 4154 then .alpha [1] [4, 5, 6, 10, 16, 18]
 else .alpha [1] [4, 5, 6, 16, 17, 18]))))
 else (bif Nat.ble i 4161 then (bif Nat.ble i 4158 then (bif Nat.ble i 4156 then .alpha [1] [4, 5, 7, 8, 16, 18]
 else (bif Nat.ble i 4157 then .alpha [1] [4, 5, 7, 8, 17, 18]
 else .alpha [1] [4, 5, 7, 9, 15, 16]))
 else (bif Nat.ble i 4159 then .alpha [1] [4, 5, 7, 9, 15, 18]
 else (bif Nat.ble i 4160 then .alpha [1] [4, 5, 7, 9, 16, 18]
 else .alpha [1] [4, 5, 7, 9, 17, 18])))
 else (bif Nat.ble i 4164 then (bif Nat.ble i 4162 then .alpha [1] [4, 5, 7, 10, 15, 17]
 else (bif Nat.ble i 4163 then .alpha [1] [4, 5, 7, 10, 15, 18]
 else .alpha [1] [4, 5, 7, 10, 16, 17]))
 else (bif Nat.ble i 4165 then .alpha [1] [4, 5, 7, 10, 17, 18]
 else (bif Nat.ble i 4166 then .alpha [1] [4, 5, 7, 16, 17, 18]
 else .alpha [1] [4, 5, 8, 9, 17, 18])))))
 else (bif Nat.ble i 4179 then (bif Nat.ble i 4173 then (bif Nat.ble i 4170 then (bif Nat.ble i 4168 then .alpha [1] [4, 5, 8, 10, 16, 17]
 else (bif Nat.ble i 4169 then .alpha [1] [4, 5, 8, 10, 16, 18]
 else .alpha [1] [4, 5, 8, 10, 17, 18]))
 else (bif Nat.ble i 4171 then .alpha [1] [4, 5, 9, 10, 15, 17]
 else (bif Nat.ble i 4172 then .alpha [1] [4, 5, 9, 10, 15, 18]
 else .alpha [1] [4, 5, 9, 10, 16, 17])))
 else (bif Nat.ble i 4176 then (bif Nat.ble i 4174 then .alpha [1] [4, 5, 9, 10, 16, 18]
 else (bif Nat.ble i 4175 then .alpha [1] [4, 5, 9, 10, 17, 18]
 else .alpha [1] [4, 5, 9, 15, 16, 18]))
 else (bif Nat.ble i 4177 then .alpha [1] [4, 5, 9, 15, 17, 18]
 else (bif Nat.ble i 4178 then .alpha [1] [4, 5, 9, 16, 17, 18]
 else .alpha [1] [4, 5, 10, 15, 17, 18]))))
 else (bif Nat.ble i 4185 then (bif Nat.ble i 4182 then (bif Nat.ble i 4180 then .alpha [1] [4, 5, 10, 16, 17, 18]
 else (bif Nat.ble i 4181 then .alpha [1] [4, 6, 7, 8, 16, 17]
 else .alpha [1] [4, 6, 7, 8, 16, 18]))
 else (bif Nat.ble i 4183 then .alpha [1] [4, 6, 7, 8, 17, 18]
 else (bif Nat.ble i 4184 then .alpha [1] [4, 6, 7, 9, 16, 17]
 else .alpha [1] [4, 6, 7, 9, 17, 18])))
 else (bif Nat.ble i 4188 then (bif Nat.ble i 4186 then .alpha [1] [4, 6, 7, 10, 16, 17]
 else (bif Nat.ble i 4187 then .alpha [1] [4, 6, 7, 10, 16, 18]
 else .alpha [1] [4, 6, 7, 10, 17, 18]))
 else (bif Nat.ble i 4189 then .alpha [1] [4, 6, 7, 15, 17, 18]
 else (bif Nat.ble i 4190 then .alpha [1] [4, 6, 7, 16, 17, 18]
 else .alpha [1] [4, 6, 8, 9, 15, 18]))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 4215 then (bif Nat.ble i 4203 then (bif Nat.ble i 4197 then (bif Nat.ble i 4194 then (bif Nat.ble i 4192 then .alpha [1] [4, 6, 8, 9, 16, 17]
 else (bif Nat.ble i 4193 then .alpha [1] [4, 6, 8, 9, 16, 18]
 else .alpha [1] [4, 6, 8, 9, 17, 18]))
 else (bif Nat.ble i 4195 then .alpha [1] [4, 6, 8, 10, 15, 17]
 else (bif Nat.ble i 4196 then .alpha [1] [4, 6, 8, 10, 15, 18]
 else .alpha [1] [4, 6, 8, 10, 16, 17])))
 else (bif Nat.ble i 4200 then (bif Nat.ble i 4198 then .alpha [1] [4, 6, 8, 10, 16, 18]
 else (bif Nat.ble i 4199 then .alpha [1] [4, 6, 8, 10, 17, 18]
 else .alpha [1] [4, 6, 8, 15, 17, 18]))
 else (bif Nat.ble i 4201 then .alpha [1] [4, 6, 9, 10, 15, 17]
 else (bif Nat.ble i 4202 then .alpha [1] [4, 6, 9, 10, 16, 18]
 else .alpha [1] [4, 6, 9, 10, 17, 18]))))
 else (bif Nat.ble i 4209 then (bif Nat.ble i 4206 then (bif Nat.ble i 4204 then .alpha [1] [4, 6, 9, 15, 17, 18]
 else (bif Nat.ble i 4205 then .alpha [1] [4, 6, 9, 16, 17, 18]
 else .alpha [1] [4, 6, 10, 15, 16, 18]))
 else (bif Nat.ble i 4207 then .alpha [1] [4, 6, 10, 15, 17, 18]
 else (bif Nat.ble i 4208 then .alpha [1] [4, 6, 10, 16, 17, 18]
 else .alpha [1] [4, 7, 8, 9, 16, 18])))
 else (bif Nat.ble i 4212 then (bif Nat.ble i 4210 then .alpha [1] [4, 7, 8, 9, 17, 18]
 else (bif Nat.ble i 4211 then .alpha [1] [4, 7, 8, 10, 15, 16]
 else .alpha [1] [4, 7, 8, 10, 15, 17]))
 else (bif Nat.ble i 4213 then .alpha [1] [4, 7, 8, 10, 15, 18]
 else (bif Nat.ble i 4214 then .alpha [1] [4, 7, 8, 10, 16, 17]
 else .alpha [1] [4, 7, 8, 10, 16, 18])))))
 else (bif Nat.ble i 4227 then (bif Nat.ble i 4221 then (bif Nat.ble i 4218 then (bif Nat.ble i 4216 then .alpha [1] [4, 7, 8, 10, 17, 18]
 else (bif Nat.ble i 4217 then .alpha [1] [4, 7, 8, 15, 17, 18]
 else .alpha [1] [4, 7, 8, 16, 17, 18]))
 else (bif Nat.ble i 4219 then .alpha [1] [4, 7, 9, 10, 15, 18]
 else (bif Nat.ble i 4220 then .alpha [1] [4, 7, 9, 10, 16, 17]
 else .alpha [1] [4, 7, 9, 10, 16, 18])))
 else (bif Nat.ble i 4224 then (bif Nat.ble i 4222 then .alpha [1] [4, 7, 9, 10, 17, 18]
 else (bif Nat.ble i 4223 then .alpha [1] [4, 7, 9, 15, 16, 18]
 else .alpha [1] [4, 7, 9, 15, 17, 18]))
 else (bif Nat.ble i 4225 then .alpha [1] [4, 7, 9, 16, 17, 18]
 else (bif Nat.ble i 4226 then .alpha [1] [4, 7, 10, 15, 17, 18]
 else .alpha [1] [4, 7, 10, 16, 17, 18]))))
 else (bif Nat.ble i 4233 then (bif Nat.ble i 4230 then (bif Nat.ble i 4228 then .alpha [1] [4, 8, 9, 10, 16, 18]
 else (bif Nat.ble i 4229 then .alpha [1] [4, 8, 9, 10, 17, 18]
 else .alpha [1] [4, 8, 9, 15, 17, 18]))
 else (bif Nat.ble i 4231 then .alpha [1] [4, 8, 9, 16, 17, 18]
 else (bif Nat.ble i 4232 then .alpha [1] [4, 8, 10, 15, 16, 17]
 else .alpha [1] [4, 8, 10, 15, 16, 18])))
 else (bif Nat.ble i 4236 then (bif Nat.ble i 4234 then .alpha [1] [4, 8, 10, 15, 17, 18]
 else (bif Nat.ble i 4235 then .alpha [1] [4, 8, 10, 16, 17, 18]
 else .alpha [1] [4, 9, 10, 15, 16, 18]))
 else (bif Nat.ble i 4237 then .alpha [1] [4, 9, 10, 15, 17, 18]
 else (bif Nat.ble i 4238 then .alpha [1] [4, 9, 10, 16, 17, 18]
 else .alpha [1] [5, 6, 7, 8, 16, 17]))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 4263 then (bif Nat.ble i 4251 then (bif Nat.ble i 4245 then (bif Nat.ble i 4242 then (bif Nat.ble i 4240 then .alpha [1] [5, 6, 7, 8, 16, 18]
 else (bif Nat.ble i 4241 then .alpha [1] [5, 6, 7, 8, 17, 18]
 else .alpha [1] [5, 6, 7, 9, 15, 18]))
 else (bif Nat.ble i 4243 then .alpha [1] [5, 6, 7, 9, 16, 17]
 else (bif Nat.ble i 4244 then .alpha [1] [5, 6, 7, 9, 16, 18]
 else .alpha [1] [5, 6, 7, 9, 17, 18])))
 else (bif Nat.ble i 4248 then (bif Nat.ble i 4246 then .alpha [1] [5, 6, 7, 10, 15, 18]
 else (bif Nat.ble i 4247 then .alpha [1] [5, 6, 7, 10, 16, 17]
 else .alpha [1] [5, 6, 7, 10, 16, 18]))
 else (bif Nat.ble i 4249 then .alpha [1] [5, 6, 7, 10, 17, 18]
 else (bif Nat.ble i 4250 then .alpha [1] [5, 6, 7, 15, 17, 18]
 else .alpha [1] [5, 6, 7, 16, 17, 18]))))
 else (bif Nat.ble i 4257 then (bif Nat.ble i 4254 then (bif Nat.ble i 4252 then .alpha [1] [5, 6, 8, 9, 16, 17]
 else (bif Nat.ble i 4253 then .alpha [1] [5, 6, 8, 9, 16, 18]
 else .alpha [1] [5, 6, 8, 9, 17, 18]))
 else (bif Nat.ble i 4255 then .alpha [1] [5, 6, 8, 10, 15, 17]
 else (bif Nat.ble i 4256 then .alpha [1] [5, 6, 8, 10, 16, 17]
 else .alpha [1] [5, 6, 8, 10, 16, 18])))
 else (bif Nat.ble i 4260 then (bif Nat.ble i 4258 then .alpha [1] [5, 6, 8, 10, 17, 18]
 else (bif Nat.ble i 4259 then .alpha [1] [5, 6, 8, 15, 16, 18]
 else .alpha [1] [5, 6, 8, 15, 17, 18]))
 else (bif Nat.ble i 4261 then .alpha [1] [5, 6, 8, 16, 17, 18]
 else (bif Nat.ble i 4262 then .alpha [1] [5, 6, 9, 10, 15, 17]
 else .alpha [1] [5, 6, 9, 10, 15, 18])))))
 else (bif Nat.ble i 4275 then (bif Nat.ble i 4269 then (bif Nat.ble i 4266 then (bif Nat.ble i 4264 then .alpha [1] [5, 6, 9, 10, 16, 17]
 else (bif Nat.ble i 4265 then .alpha [1] [5, 6, 9, 10, 16, 18]
 else .alpha [1] [5, 6, 9, 10, 17, 18]))
 else (bif Nat.ble i 4267 then .alpha [1] [5, 6, 9, 15, 17, 18]
 else (bif Nat.ble i 4268 then .alpha [1] [5, 6, 9, 16, 17, 18]
 else .alpha [1] [5, 6, 10, 15, 17, 18])))
 else (bif Nat.ble i 4272 then (bif Nat.ble i 4270 then .alpha [1] [5, 6, 10, 16, 17, 18]
 else (bif Nat.ble i 4271 then .alpha [1] [5, 7, 8, 9, 15, 17]
 else .alpha [1] [5, 7, 8, 9, 16, 17]))
 else (bif Nat.ble i 4273 then .alpha [1] [5, 7, 8, 9, 16, 18]
 else (bif Nat.ble i 4274 then .alpha [1] [5, 7, 8, 9, 17, 18]
 else .alpha [1] [5, 7, 8, 10, 15, 16]))))
 else (bif Nat.ble i 4281 then (bif Nat.ble i 4278 then (bif Nat.ble i 4276 then .alpha [1] [5, 7, 8, 10, 16, 17]
 else (bif Nat.ble i 4277 then .alpha [1] [5, 7, 8, 10, 16, 18]
 else .alpha [1] [5, 7, 8, 10, 17, 18]))
 else (bif Nat.ble i 4279 then .alpha [1] [5, 7, 8, 15, 17, 18]
 else (bif Nat.ble i 4280 then .alpha [1] [5, 7, 8, 16, 17, 18]
 else .alpha [1] [5, 7, 9, 10, 15, 18])))
 else (bif Nat.ble i 4284 then (bif Nat.ble i 4282 then .alpha [1] [5, 7, 9, 10, 16, 17]
 else (bif Nat.ble i 4283 then .alpha [1] [5, 7, 9, 10, 16, 18]
 else .alpha [1] [5, 7, 9, 10, 17, 18]))
 else (bif Nat.ble i 4285 then .alpha [1] [5, 7, 9, 15, 17, 18]
 else (bif Nat.ble i 4286 then .alpha [1] [5, 7, 9, 16, 17, 18]
 else .alpha [1] [5, 7, 10, 15, 16, 17]))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 4311 then (bif Nat.ble i 4299 then (bif Nat.ble i 4293 then (bif Nat.ble i 4290 then (bif Nat.ble i 4288 then .alpha [1] [5, 7, 10, 15, 16, 18]
 else (bif Nat.ble i 4289 then .alpha [1] [5, 7, 10, 15, 17, 18]
 else .alpha [1] [5, 7, 10, 16, 17, 18]))
 else (bif Nat.ble i 4291 then .alpha [1] [5, 8, 9, 10, 16, 17]
 else (bif Nat.ble i 4292 then .alpha [1] [5, 8, 9, 10, 16, 18]
 else .alpha [1] [5, 8, 9, 10, 17, 18])))
 else (bif Nat.ble i 4296 then (bif Nat.ble i 4294 then .alpha [1] [5, 8, 9, 15, 17, 18]
 else (bif Nat.ble i 4295 then .alpha [1] [5, 8, 9, 16, 17, 18]
 else .alpha [1] [5, 8, 10, 15, 16, 18]))
 else (bif Nat.ble i 4297 then .alpha [1] [5, 8, 10, 15, 17, 18]
 else (bif Nat.ble i 4298 then .alpha [1] [5, 8, 10, 16, 17, 18]
 else .alpha [1] [5, 9, 10, 15, 17, 18]))))
 else (bif Nat.ble i 4305 then (bif Nat.ble i 4302 then (bif Nat.ble i 4300 then .alpha [1] [5, 9, 10, 16, 17, 18]
 else (bif Nat.ble i 4301 then .alpha [1] [5, 10, 15, 16, 17, 18]
 else .alpha [1] [6, 7, 8, 9, 15, 18]))
 else (bif Nat.ble i 4303 then .alpha [1] [6, 7, 8, 9, 16, 18]
 else (bif Nat.ble i 4304 then .alpha [1] [6, 7, 8, 9, 17, 18]
 else .alpha [1] [6, 7, 8, 10, 15, 17])))
 else (bif Nat.ble i 4308 then (bif Nat.ble i 4306 then .alpha [1] [6, 7, 8, 10, 15, 18]
 else (bif Nat.ble i 4307 then .alpha [1] [6, 7, 8, 10, 16, 17]
 else .alpha [1] [6, 7, 8, 10, 16, 18]))
 else (bif Nat.ble i 4309 then .alpha [1] [6, 7, 8, 10, 17, 18]
 else (bif Nat.ble i 4310 then .alpha [1] [6, 7, 8, 15, 17, 18]
 else .alpha [1] [6, 7, 8, 16, 17, 18])))))
 else (bif Nat.ble i 4323 then (bif Nat.ble i 4317 then (bif Nat.ble i 4314 then (bif Nat.ble i 4312 then .alpha [1] [6, 7, 9, 10, 15, 17]
 else (bif Nat.ble i 4313 then .alpha [1] [6, 7, 9, 10, 15, 18]
 else .alpha [1] [6, 7, 9, 10, 16, 17]))
 else (bif Nat.ble i 4315 then .alpha [1] [6, 7, 9, 10, 16, 18]
 else (bif Nat.ble i 4316 then .alpha [1] [6, 7, 9, 10, 17, 18]
 else .alpha [1] [6, 7, 9, 15, 16, 18])))
 else (bif Nat.ble i 4320 then (bif Nat.ble i 4318 then .alpha [1] [6, 7, 9, 15, 17, 18]
 else (bif Nat.ble i 4319 then .alpha [1] [6, 7, 9, 16, 17, 18]
 else .alpha [1] [6, 7, 10, 15, 17, 18]))
 else (bif Nat.ble i 4321 then .alpha [1] [6, 7, 10, 16, 17, 18]
 else (bif Nat.ble i 4322 then .alpha [1] [6, 8, 9, 10, 15, 17]
 else .alpha [1] [6, 8, 9, 10, 15, 18]))))
 else (bif Nat.ble i 4329 then (bif Nat.ble i 4326 then (bif Nat.ble i 4324 then .alpha [1] [6, 8, 9, 10, 16, 17]
 else (bif Nat.ble i 4325 then .alpha [1] [6, 8, 9, 10, 16, 18]
 else .alpha [1] [6, 8, 9, 10, 17, 18]))
 else (bif Nat.ble i 4327 then .alpha [1] [6, 8, 9, 15, 17, 18]
 else (bif Nat.ble i 4328 then .alpha [1] [6, 8, 9, 16, 17, 18]
 else .alpha [1] [6, 8, 10, 15, 16, 17])))
 else (bif Nat.ble i 4332 then (bif Nat.ble i 4330 then .alpha [1] [6, 8, 10, 15, 17, 18]
 else (bif Nat.ble i 4331 then .alpha [1] [6, 8, 10, 16, 17, 18]
 else .alpha [1] [6, 9, 10, 15, 16, 18]))
 else (bif Nat.ble i 4333 then .alpha [1] [6, 9, 10, 15, 17, 18]
 else (bif Nat.ble i 4334 then .alpha [1] [6, 9, 10, 16, 17, 18]
 else .alpha [1] [6, 9, 15, 16, 17, 18]))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 4359 then (bif Nat.ble i 4347 then (bif Nat.ble i 4341 then (bif Nat.ble i 4338 then (bif Nat.ble i 4336 then .alpha [1] [6, 10, 15, 16, 17, 18]
 else (bif Nat.ble i 4337 then .alpha [1] [7, 8, 9, 10, 16, 17]
 else .alpha [1] [7, 8, 9, 10, 16, 18]))
 else (bif Nat.ble i 4339 then .alpha [1] [7, 8, 9, 10, 17, 18]
 else (bif Nat.ble i 4340 then .alpha [1] [7, 8, 9, 15, 17, 18]
 else .alpha [1] [7, 8, 9, 16, 17, 18])))
 else (bif Nat.ble i 4344 then (bif Nat.ble i 4342 then .alpha [1] [7, 8, 10, 15, 16, 18]
 else (bif Nat.ble i 4343 then .alpha [1] [7, 8, 10, 15, 17, 18]
 else .alpha [1] [7, 8, 10, 16, 17, 18]))
 else (bif Nat.ble i 4345 then .alpha [1] [7, 9, 10, 15, 17, 18]
 else (bif Nat.ble i 4346 then .alpha [1] [7, 9, 10, 16, 17, 18]
 else .alpha [1] [7, 9, 15, 16, 17, 18]))))
 else (bif Nat.ble i 4353 then (bif Nat.ble i 4350 then (bif Nat.ble i 4348 then .alpha [1] [7, 10, 15, 16, 17, 18]
 else (bif Nat.ble i 4349 then .alpha [1] [8, 9, 10, 15, 17, 18]
 else .alpha [1] [8, 9, 10, 16, 17, 18]))
 else (bif Nat.ble i 4351 then .alpha [1] [8, 10, 15, 16, 17, 18]
 else (bif Nat.ble i 4352 then .alpha [1] [9, 10, 15, 16, 17, 18]
 else .alpha [2] [0, 1, 2, 3, 19, 20])))
 else (bif Nat.ble i 4356 then (bif Nat.ble i 4354 then .alpha [2] [0, 1, 2, 4, 19, 20]
 else (bif Nat.ble i 4355 then .alpha [2] [0, 1, 2, 5, 19, 20]
 else .alpha [2] [0, 1, 2, 6, 19, 20]))
 else (bif Nat.ble i 4357 then .alpha [2] [0, 1, 2, 7, 19, 20]
 else (bif Nat.ble i 4358 then .alpha [2] [0, 1, 2, 8, 19, 20]
 else .alpha [2] [0, 1, 2, 9, 19, 20])))))
 else (bif Nat.ble i 4371 then (bif Nat.ble i 4365 then (bif Nat.ble i 4362 then (bif Nat.ble i 4360 then .alpha [2] [0, 1, 2, 10, 19, 20]
 else (bif Nat.ble i 4361 then .alpha [2] [0, 1, 2, 19, 20, 21]
 else .alpha [2] [0, 1, 3, 4, 19, 20]))
 else (bif Nat.ble i 4363 then .alpha [2] [0, 1, 3, 5, 19, 20]
 else (bif Nat.ble i 4364 then .alpha [2] [0, 1, 3, 5, 19, 21]
 else .alpha [2] [0, 1, 3, 5, 20, 21])))
 else (bif Nat.ble i 4368 then (bif Nat.ble i 4366 then .alpha [2] [0, 1, 3, 6, 19, 20]
 else (bif Nat.ble i 4367 then .alpha [2] [0, 1, 3, 7, 19, 20]
 else .alpha [2] [0, 1, 3, 7, 19, 21]))
 else (bif Nat.ble i 4369 then .alpha [2] [0, 1, 3, 8, 19, 20]
 else (bif Nat.ble i 4370 then .alpha [2] [0, 1, 3, 8, 19, 21]
 else .alpha [2] [0, 1, 3, 9, 19, 20]))))
 else (bif Nat.ble i 4377 then (bif Nat.ble i 4374 then (bif Nat.ble i 4372 then .alpha [2] [0, 1, 3, 9, 19, 21]
 else (bif Nat.ble i 4373 then .alpha [2] [0, 1, 3, 9, 20, 21]
 else .alpha [2] [0, 1, 3, 10, 19, 20]))
 else (bif Nat.ble i 4375 then .alpha [2] [0, 1, 3, 10, 19, 21]
 else (bif Nat.ble i 4376 then .alpha [2] [0, 1, 3, 10, 20, 21]
 else .alpha [2] [0, 1, 3, 19, 20, 21])))
 else (bif Nat.ble i 4380 then (bif Nat.ble i 4378 then .alpha [2] [0, 1, 4, 5, 19, 20]
 else (bif Nat.ble i 4379 then .alpha [2] [0, 1, 4, 5, 20, 21]
 else .alpha [2] [0, 1, 4, 6, 19, 20]))
 else (bif Nat.ble i 4381 then .alpha [2] [0, 1, 4, 7, 19, 20]
 else (bif Nat.ble i 4382 then .alpha [2] [0, 1, 4, 7, 20, 21]
 else .alpha [2] [0, 1, 4, 8, 19, 20]))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 4407 then (bif Nat.ble i 4395 then (bif Nat.ble i 4389 then (bif Nat.ble i 4386 then (bif Nat.ble i 4384 then .alpha [2] [0, 1, 4, 8, 20, 21]
 else (bif Nat.ble i 4385 then .alpha [2] [0, 1, 4, 9, 19, 20]
 else .alpha [2] [0, 1, 4, 9, 20, 21]))
 else (bif Nat.ble i 4387 then .alpha [2] [0, 1, 4, 10, 19, 20]
 else (bif Nat.ble i 4388 then .alpha [2] [0, 1, 4, 10, 19, 21]
 else .alpha [2] [0, 1, 4, 10, 20, 21])))
 else (bif Nat.ble i 4392 then (bif Nat.ble i 4390 then .alpha [2] [0, 1, 4, 10, 20, 22]
 else (bif Nat.ble i 4391 then .alpha [2] [0, 1, 4, 19, 20, 21]
 else .alpha [2] [0, 1, 5, 6, 19, 20]))
 else (bif Nat.ble i 4393 then .alpha [2] [0, 1, 5, 7, 19, 20]
 else (bif Nat.ble i 4394 then .alpha [2] [0, 1, 5, 8, 19, 20]
 else .alpha [2] [0, 1, 5, 8, 20, 21]))))
 else (bif Nat.ble i 4401 then (bif Nat.ble i 4398 then (bif Nat.ble i 4396 then .alpha [2] [0, 1, 5, 9, 19, 20]
 else (bif Nat.ble i 4397 then .alpha [2] [0, 1, 5, 10, 19, 20]
 else .alpha [2] [0, 1, 5, 19, 20, 21]))
 else (bif Nat.ble i 4399 then .alpha [2] [0, 1, 6, 7, 19, 20]
 else (bif Nat.ble i 4400 then .alpha [2] [0, 1, 6, 8, 19, 20]
 else .alpha [2] [0, 1, 7, 8, 19, 20])))
 else (bif Nat.ble i 4404 then (bif Nat.ble i 4402 then .alpha [2] [0, 1, 8, 9, 19, 20]
 else (bif Nat.ble i 4403 then .alpha [2] [0, 1, 8, 19, 20, 21]
 else .alpha [2] [0, 1, 9, 10, 19, 20]))
 else (bif Nat.ble i 4405 then .alpha [2] [0, 1, 10, 19, 20, 21]
 else (bif Nat.ble i 4406 then .alpha [2] [0, 1, 19, 20, 21, 22]
 else .alpha [2] [0, 2, 3, 4, 19, 20])))))
 else (bif Nat.ble i 4419 then (bif Nat.ble i 4413 then (bif Nat.ble i 4410 then (bif Nat.ble i 4408 then .alpha [2] [0, 2, 3, 5, 19, 20]
 else (bif Nat.ble i 4409 then .alpha [2] [0, 2, 3, 5, 19, 21]
 else .alpha [2] [0, 2, 3, 5, 19, 22]))
 else (bif Nat.ble i 4411 then .alpha [2] [0, 2, 3, 5, 20, 21]
 else (bif Nat.ble i 4412 then .alpha [2] [0, 2, 3, 5, 21, 22]
 else .alpha [2] [0, 2, 3, 6, 19, 20])))
 else (bif Nat.ble i 4416 then (bif Nat.ble i 4414 then .alpha [2] [0, 2, 3, 6, 19, 21]
 else (bif Nat.ble i 4415 then .alpha [2] [0, 2, 3, 6, 19, 22]
 else .alpha [2] [0, 2, 3, 6, 20, 21]))
 else (bif Nat.ble i 4417 then .alpha [2] [0, 2, 3, 6, 21, 22]
 else (bif Nat.ble i 4418 then .alpha [2] [0, 2, 3, 7, 19, 20]
 else .alpha [2] [0, 2, 3, 7, 19, 21]))))
 else (bif Nat.ble i 4425 then (bif Nat.ble i 4422 then (bif Nat.ble i 4420 then .alpha [2] [0, 2, 3, 7, 19, 22]
 else (bif Nat.ble i 4421 then .alpha [2] [0, 2, 3, 8, 19, 20]
 else .alpha [2] [0, 2, 3, 8, 19, 21]))
 else (bif Nat.ble i 4423 then .alpha [2] [0, 2, 3, 9, 19, 20]
 else (bif Nat.ble i 4424 then .alpha [2] [0, 2, 3, 9, 19, 21]
 else .alpha [2] [0, 2, 3, 10, 19, 20])))
 else (bif Nat.ble i 4428 then (bif Nat.ble i 4426 then .alpha [2] [0, 2, 3, 10, 19, 21]
 else (bif Nat.ble i 4427 then .alpha [2] [0, 2, 3, 10, 19, 22]
 else .alpha [2] [0, 2, 3, 10, 21, 22]))
 else (bif Nat.ble i 4429 then .alpha [2] [0, 2, 3, 19, 21, 22]
 else (bif Nat.ble i 4430 then .alpha [2] [0, 2, 4, 5, 19, 20]
 else .alpha [2] [0, 2, 4, 5, 19, 21]))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 4455 then (bif Nat.ble i 4443 then (bif Nat.ble i 4437 then (bif Nat.ble i 4434 then (bif Nat.ble i 4432 then .alpha [2] [0, 2, 4, 5, 19, 22]
 else (bif Nat.ble i 4433 then .alpha [2] [0, 2, 4, 6, 19, 20]
 else .alpha [2] [0, 2, 4, 6, 19, 21]))
 else (bif Nat.ble i 4435 then .alpha [2] [0, 2, 4, 6, 20, 21]
 else (bif Nat.ble i 4436 then .alpha [2] [0, 2, 4, 6, 21, 22]
 else .alpha [2] [0, 2, 4, 7, 19, 20])))
 else (bif Nat.ble i 4440 then (bif Nat.ble i 4438 then .alpha [2] [0, 2, 4, 7, 19, 21]
 else (bif Nat.ble i 4439 then .alpha [2] [0, 2, 4, 7, 19, 22]
 else .alpha [2] [0, 2, 4, 7, 20, 21]))
 else (bif Nat.ble i 4441 then .alpha [2] [0, 2, 4, 7, 20, 22]
 else (bif Nat.ble i 4442 then .alpha [2] [0, 2, 4, 8, 19, 20]
 else .alpha [2] [0, 2, 4, 8, 19, 21]))))
 else (bif Nat.ble i 4449 then (bif Nat.ble i 4446 then (bif Nat.ble i 4444 then .alpha [2] [0, 2, 4, 8, 20, 21]
 else (bif Nat.ble i 4445 then .alpha [2] [0, 2, 4, 8, 20, 22]
 else .alpha [2] [0, 2, 4, 9, 19, 20]))
 else (bif Nat.ble i 4447 then .alpha [2] [0, 2, 4, 9, 19, 21]
 else (bif Nat.ble i 4448 then .alpha [2] [0, 2, 4, 9, 19, 22]
 else .alpha [2] [0, 2, 4, 10, 19, 20])))
 else (bif Nat.ble i 4452 then (bif Nat.ble i 4450 then .alpha [2] [0, 2, 4, 10, 19, 21]
 else (bif Nat.ble i 4451 then .alpha [2] [0, 2, 4, 10, 20, 21]
 else .alpha [2] [0, 2, 4, 19, 20, 21]))
 else (bif Nat.ble i 4453 then .alpha [2] [0, 2, 5, 6, 19, 20]
 else (bif Nat.ble i 4454 then .alpha [2] [0, 2, 5, 6, 19, 21]
 else .alpha [2] [0, 2, 5, 6, 20, 21])))))
 else (bif Nat.ble i 4467 then (bif Nat.ble i 4461 then (bif Nat.ble i 4458 then (bif Nat.ble i 4456 then .alpha [2] [0, 2, 5, 6, 21, 22]
 else (bif Nat.ble i 4457 then .alpha [2] [0, 2, 5, 7, 19, 20]
 else .alpha [2] [0, 2, 5, 8, 19, 20]))
 else (bif Nat.ble i 4459 then .alpha [2] [0, 2, 5, 8, 19, 21]
 else (bif Nat.ble i 4460 then .alpha [2] [0, 2, 5, 8, 20, 21]
 else .alpha [2] [0, 2, 5, 9, 19, 20])))
 else (bif Nat.ble i 4464 then (bif Nat.ble i 4462 then .alpha [2] [0, 2, 5, 9, 20, 21]
 else (bif Nat.ble i 4463 then .alpha [2] [0, 2, 5, 10, 19, 20]
 else .alpha [2] [0, 2, 5, 10, 19, 21]))
 else (bif Nat.ble i 4465 then .alpha [2] [0, 2, 5, 10, 20, 21]
 else (bif Nat.ble i 4466 then .alpha [2] [0, 2, 5, 10, 20, 22]
 else .alpha [2] [0, 2, 5, 19, 20, 21]))))
 else (bif Nat.ble i 4473 then (bif Nat.ble i 4470 then (bif Nat.ble i 4468 then .alpha [2] [0, 2, 5, 19, 20, 22]
 else (bif Nat.ble i 4469 then .alpha [2] [0, 2, 5, 19, 21, 22]
 else .alpha [2] [0, 2, 6, 7, 19, 20]))
 else (bif Nat.ble i 4471 then .alpha [2] [0, 2, 6, 7, 19, 21]
 else (bif Nat.ble i 4472 then .alpha [2] [0, 2, 6, 7, 19, 22]
 else .alpha [2] [0, 2, 6, 7, 20, 21])))
 else (bif Nat.ble i 4476 then (bif Nat.ble i 4474 then .alpha [2] [0, 2, 6, 7, 21, 22]
 else (bif Nat.ble i 4475 then .alpha [2] [0, 2, 6, 8, 19, 20]
 else .alpha [2] [0, 2, 6, 8, 19, 21]))
 else (bif Nat.ble i 4477 then .alpha [2] [0, 2, 6, 8, 20, 21]
 else (bif Nat.ble i 4478 then .alpha [2] [0, 2, 6, 8, 21, 22]
 else .alpha [2] [0, 2, 6, 9, 19, 20]))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 4503 then (bif Nat.ble i 4491 then (bif Nat.ble i 4485 then (bif Nat.ble i 4482 then (bif Nat.ble i 4480 then .alpha [2] [0, 2, 6, 19, 20, 21]
 else (bif Nat.ble i 4481 then .alpha [2] [0, 2, 6, 19, 21, 22]
 else .alpha [2] [0, 2, 6, 20, 21, 22]))
 else (bif Nat.ble i 4483 then .alpha [2] [0, 2, 7, 8, 19, 20]
 else (bif Nat.ble i 4484 then .alpha [2] [0, 2, 7, 8, 19, 21]
 else .alpha [2] [0, 2, 7, 10, 19, 20])))
 else (bif Nat.ble i 4488 then (bif Nat.ble i 4486 then .alpha [2] [0, 2, 7, 10, 19, 21]
 else (bif Nat.ble i 4487 then .alpha [2] [0, 2, 7, 19, 21, 22]
 else .alpha [2] [0, 2, 8, 19, 20, 21]))
 else (bif Nat.ble i 4489 then .alpha [2] [0, 2, 9, 10, 19, 20]
 else (bif Nat.ble i 4490 then .alpha [2] [0, 2, 9, 19, 20, 21]
 else .alpha [2] [0, 2, 10, 19, 20, 21]))))
 else (bif Nat.ble i 4497 then (bif Nat.ble i 4494 then (bif Nat.ble i 4492 then .alpha [2] [0, 2, 19, 20, 21, 22]
 else (bif Nat.ble i 4493 then .alpha [2] [0, 3, 4, 5, 19, 20]
 else .alpha [2] [0, 3, 4, 6, 19, 20]))
 else (bif Nat.ble i 4495 then .alpha [2] [0, 3, 4, 7, 19, 20]
 else (bif Nat.ble i 4496 then .alpha [2] [0, 3, 4, 8, 19, 20]
 else .alpha [2] [0, 3, 4, 9, 19, 20])))
 else (bif Nat.ble i 4500 then (bif Nat.ble i 4498 then .alpha [2] [0, 3, 4, 9, 19, 21]
 else (bif Nat.ble i 4499 then .alpha [2] [0, 3, 4, 9, 20, 21]
 else .alpha [2] [0, 3, 4, 9, 20, 22]))
 else (bif Nat.ble i 4501 then .alpha [2] [0, 3, 4, 10, 19, 20]
 else (bif Nat.ble i 4502 then .alpha [2] [0, 3, 4, 10, 19, 21]
 else .alpha [2] [0, 3, 4, 10, 20, 21])))))
 else (bif Nat.ble i 4515 then (bif Nat.ble i 4509 then (bif Nat.ble i 4506 then (bif Nat.ble i 4504 then .alpha [2] [0, 3, 5, 6, 19, 20]
 else (bif Nat.ble i 4505 then .alpha [2] [0, 3, 5, 6, 19, 21]
 else .alpha [2] [0, 3, 5, 6, 19, 22]))
 else (bif Nat.ble i 4507 then .alpha [2] [0, 3, 5, 6, 20, 21]
 else (bif Nat.ble i 4508 then .alpha [2] [0, 3, 5, 6, 20, 22]
 else .alpha [2] [0, 3, 5, 7, 19, 20])))
 else (bif Nat.ble i 4512 then (bif Nat.ble i 4510 then .alpha [2] [0, 3, 5, 7, 19, 21]
 else (bif Nat.ble i 4511 then .alpha [2] [0, 3, 5, 7, 20, 21]
 else .alpha [2] [0, 3, 5, 7, 21, 22]))
 else (bif Nat.ble i 4513 then .alpha [2] [0, 3, 5, 8, 19, 20]
 else (bif Nat.ble i 4514 then .alpha [2] [0, 3, 5, 8, 19, 21]
 else .alpha [2] [0, 3, 5, 8, 19, 22]))))
 else (bif Nat.ble i 4521 then (bif Nat.ble i 4518 then (bif Nat.ble i 4516 then .alpha [2] [0, 3, 5, 8, 20, 21]
 else (bif Nat.ble i 4517 then .alpha [2] [0, 3, 5, 8, 21, 22]
 else .alpha [2] [0, 3, 5, 9, 19, 20]))
 else (bif Nat.ble i 4519 then .alpha [2] [0, 3, 5, 9, 20, 21]
 else (bif Nat.ble i 4520 then .alpha [2] [0, 3, 5, 10, 19, 20]
 else .alpha [2] [0, 3, 5, 10, 20, 21])))
 else (bif Nat.ble i 4524 then (bif Nat.ble i 4522 then .alpha [2] [0, 3, 5, 19, 20, 21]
 else (bif Nat.ble i 4523 then .alpha [2] [0, 3, 5, 19, 21, 22]
 else .alpha [2] [0, 3, 6, 7, 19, 20]))
 else (bif Nat.ble i 4525 then .alpha [2] [0, 3, 6, 7, 19, 21]
 else (bif Nat.ble i 4526 then .alpha [2] [0, 3, 6, 7, 20, 21]
 else .alpha [2] [0, 3, 6, 7, 21, 22]))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 4551 then (bif Nat.ble i 4539 then (bif Nat.ble i 4533 then (bif Nat.ble i 4530 then (bif Nat.ble i 4528 then .alpha [2] [0, 3, 6, 8, 19, 20]
 else (bif Nat.ble i 4529 then .alpha [2] [0, 3, 6, 8, 19, 21]
 else .alpha [2] [0, 3, 6, 8, 20, 21]))
 else (bif Nat.ble i 4531 then .alpha [2] [0, 3, 6, 9, 19, 20]
 else (bif Nat.ble i 4532 then .alpha [2] [0, 3, 6, 9, 20, 21]
 else .alpha [2] [0, 3, 6, 9, 20, 22])))
 else (bif Nat.ble i 4536 then (bif Nat.ble i 4534 then .alpha [2] [0, 3, 6, 10, 19, 20]
 else (bif Nat.ble i 4535 then .alpha [2] [0, 3, 6, 10, 19, 21]
 else .alpha [2] [0, 3, 6, 10, 19, 22]))
 else (bif Nat.ble i 4537 then .alpha [2] [0, 3, 6, 10, 20, 21]
 else (bif Nat.ble i 4538 then .alpha [2] [0, 3, 6, 10, 21, 22]
 else .alpha [2] [0, 3, 6, 19, 20, 21]))))
 else (bif Nat.ble i 4545 then (bif Nat.ble i 4542 then (bif Nat.ble i 4540 then .alpha [2] [0, 3, 6, 19, 21, 22]
 else (bif Nat.ble i 4541 then .alpha [2] [0, 3, 7, 9, 19, 20]
 else .alpha [2] [0, 3, 7, 9, 19, 21]))
 else (bif Nat.ble i 4543 then .alpha [2] [0, 3, 7, 9, 20, 21]
 else (bif Nat.ble i 4544 then .alpha [2] [0, 3, 7, 10, 19, 20]
 else .alpha [2] [0, 3, 7, 10, 19, 21])))
 else (bif Nat.ble i 4548 then (bif Nat.ble i 4546 then .alpha [2] [0, 3, 7, 10, 20, 21]
 else (bif Nat.ble i 4547 then .alpha [2] [0, 3, 7, 19, 20, 21]
 else .alpha [2] [0, 3, 7, 19, 21, 22]))
 else (bif Nat.ble i 4549 then .alpha [2] [0, 3, 7, 20, 21, 22]
 else (bif Nat.ble i 4550 then .alpha [2] [0, 3, 8, 9, 19, 20]
 else .alpha [2] [0, 3, 8, 9, 19, 21])))))
 else (bif Nat.ble i 4563 then (bif Nat.ble i 4557 then (bif Nat.ble i 4554 then (bif Nat.ble i 4552 then .alpha [2] [0, 3, 8, 9, 20, 21]
 else (bif Nat.ble i 4553 then .alpha [2] [0, 3, 8, 9, 20, 22]
 else .alpha [2] [0, 3, 9, 10, 19, 20]))
 else (bif Nat.ble i 4555 then .alpha [2] [0, 3, 9, 10, 19, 21]
 else (bif Nat.ble i 4556 then .alpha [2] [0, 3, 9, 10, 20, 21]
 else .alpha [2] [0, 3, 9, 19, 20, 21])))
 else (bif Nat.ble i 4560 then (bif Nat.ble i 4558 then .alpha [2] [0, 3, 9, 19, 21, 22]
 else (bif Nat.ble i 4559 then .alpha [2] [0, 3, 10, 19, 20, 21]
 else .alpha [2] [0, 3, 10, 19, 20, 22]))
 else (bif Nat.ble i 4561 then .alpha [2] [0, 3, 19, 20, 21, 22]
 else (bif Nat.ble i 4562 then .alpha [2] [0, 4, 5, 6, 19, 20]
 else .alpha [2] [0, 4, 5, 6, 19, 21]))))
 else (bif Nat.ble i 4569 then (bif Nat.ble i 4566 then (bif Nat.ble i 4564 then .alpha [2] [0, 4, 5, 6, 20, 21]
 else (bif Nat.ble i 4565 then .alpha [2] [0, 4, 5, 6, 20, 22]
 else .alpha [2] [0, 4, 5, 6, 21, 22]))
 else (bif Nat.ble i 4567 then .alpha [2] [0, 4, 5, 7, 19, 20]
 else (bif Nat.ble i 4568 then .alpha [2] [0, 4, 5, 7, 19, 21]
 else .alpha [2] [0, 4, 5, 7, 20, 21])))
 else (bif Nat.ble i 4572 then (bif Nat.ble i 4570 then .alpha [2] [0, 4, 5, 7, 20, 22]
 else (bif Nat.ble i 4571 then .alpha [2] [0, 4, 5, 7, 21, 22]
 else .alpha [2] [0, 4, 5, 8, 19, 20]))
 else (bif Nat.ble i 4573 then .alpha [2] [0, 4, 5, 8, 19, 21]
 else (bif Nat.ble i 4574 then .alpha [2] [0, 4, 5, 8, 20, 21]
 else .alpha [2] [0, 4, 5, 8, 20, 22]))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 4599 then (bif Nat.ble i 4587 then (bif Nat.ble i 4581 then (bif Nat.ble i 4578 then (bif Nat.ble i 4576 then .alpha [2] [0, 4, 5, 9, 19, 20]
 else (bif Nat.ble i 4577 then .alpha [2] [0, 4, 5, 9, 19, 21]
 else .alpha [2] [0, 4, 5, 9, 20, 21]))
 else (bif Nat.ble i 4579 then .alpha [2] [0, 4, 5, 9, 20, 22]
 else (bif Nat.ble i 4580 then .alpha [2] [0, 4, 5, 9, 21, 22]
 else .alpha [2] [0, 4, 5, 10, 19, 21])))
 else (bif Nat.ble i 4584 then (bif Nat.ble i 4582 then .alpha [2] [0, 4, 5, 19, 20, 21]
 else (bif Nat.ble i 4583 then .alpha [2] [0, 4, 5, 20, 21, 22]
 else .alpha [2] [0, 4, 6, 7, 19, 20]))
 else (bif Nat.ble i 4585 then .alpha [2] [0, 4, 6, 8, 19, 20]
 else (bif Nat.ble i 4586 then .alpha [2] [0, 4, 6, 8, 19, 21]
 else .alpha [2] [0, 4, 6, 8, 20, 21]))))
 else (bif Nat.ble i 4593 then (bif Nat.ble i 4590 then (bif Nat.ble i 4588 then .alpha [2] [0, 4, 6, 8, 21, 22]
 else (bif Nat.ble i 4589 then .alpha [2] [0, 4, 6, 9, 19, 20]
 else .alpha [2] [0, 4, 6, 9, 20, 21]))
 else (bif Nat.ble i 4591 then .alpha [2] [0, 4, 6, 10, 19, 21]
 else (bif Nat.ble i 4592 then .alpha [2] [0, 4, 6, 10, 20, 21]
 else .alpha [2] [0, 4, 6, 10, 20, 22])))
 else (bif Nat.ble i 4596 then (bif Nat.ble i 4594 then .alpha [2] [0, 4, 6, 19, 20, 21]
 else (bif Nat.ble i 4595 then .alpha [2] [0, 4, 6, 20, 21, 22]
 else .alpha [2] [0, 4, 7, 8, 19, 20]))
 else (bif Nat.ble i 4597 then .alpha [2] [0, 4, 7, 9, 19, 20]
 else (bif Nat.ble i 4598 then .alpha [2] [0, 4, 7, 9, 19, 21]
 else .alpha [2] [0, 4, 7, 9, 20, 21])))))
 else (bif Nat.ble i 4611 then (bif Nat.ble i 4605 then (bif Nat.ble i 4602 then (bif Nat.ble i 4600 then .alpha [2] [0, 4, 7, 19, 20, 21]
 else (bif Nat.ble i 4601 then .alpha [2] [0, 4, 7, 20, 21, 22]
 else .alpha [2] [0, 4, 8, 9, 19, 20]))
 else (bif Nat.ble i 4603 then .alpha [2] [0, 4, 8, 9, 19, 21]
 else (bif Nat.ble i 4604 then .alpha [2] [0, 4, 8, 9, 20, 21]
 else .alpha [2] [0, 4, 8, 19, 20, 21])))
 else (bif Nat.ble i 4608 then (bif Nat.ble i 4606 then .alpha [2] [0, 4, 8, 20, 21, 22]
 else (bif Nat.ble i 4607 then .alpha [2] [0, 4, 9, 10, 19, 20]
 else .alpha [2] [0, 4, 9, 10, 20, 21]))
 else (bif Nat.ble i 4609 then .alpha [2] [0, 4, 9, 20, 21, 22]
 else (bif Nat.ble i 4610 then .alpha [2] [0, 4, 10, 19, 20, 21]
 else .alpha [2] [0, 4, 10, 20, 21, 22]))))
 else (bif Nat.ble i 4617 then (bif Nat.ble i 4614 then (bif Nat.ble i 4612 then .alpha [2] [0, 4, 19, 20, 21, 22]
 else (bif Nat.ble i 4613 then .alpha [2] [0, 5, 6, 7, 19, 20]
 else .alpha [2] [0, 5, 6, 7, 20, 21]))
 else (bif Nat.ble i 4615 then .alpha [2] [0, 5, 6, 7, 21, 22]
 else (bif Nat.ble i 4616 then .alpha [2] [0, 5, 6, 8, 19, 20]
 else .alpha [2] [0, 5, 6, 8, 20, 21])))
 else (bif Nat.ble i 4620 then (bif Nat.ble i 4618 then .alpha [2] [0, 5, 6, 9, 19, 20]
 else (bif Nat.ble i 4619 then .alpha [2] [0, 5, 6, 9, 19, 21]
 else .alpha [2] [0, 5, 6, 9, 20, 21]))
 else (bif Nat.ble i 4621 then .alpha [2] [0, 5, 6, 10, 19, 20]
 else (bif Nat.ble i 4622 then .alpha [2] [0, 5, 6, 10, 19, 21]
 else .alpha [2] [0, 5, 6, 10, 20, 21]))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 4647 then (bif Nat.ble i 4635 then (bif Nat.ble i 4629 then (bif Nat.ble i 4626 then (bif Nat.ble i 4624 then .alpha [2] [0, 5, 6, 10, 20, 22]
 else (bif Nat.ble i 4625 then .alpha [2] [0, 5, 6, 10, 21, 22]
 else .alpha [2] [0, 5, 6, 19, 20, 21]))
 else (bif Nat.ble i 4627 then .alpha [2] [0, 5, 6, 19, 21, 22]
 else (bif Nat.ble i 4628 then .alpha [2] [0, 5, 6, 20, 21, 22]
 else .alpha [2] [0, 5, 7, 8, 19, 20])))
 else (bif Nat.ble i 4632 then (bif Nat.ble i 4630 then .alpha [2] [0, 5, 7, 8, 20, 21]
 else (bif Nat.ble i 4631 then .alpha [2] [0, 5, 7, 10, 19, 20]
 else .alpha [2] [0, 5, 7, 19, 20, 21]))
 else (bif Nat.ble i 4633 then .alpha [2] [0, 5, 8, 9, 19, 20]
 else (bif Nat.ble i 4634 then .alpha [2] [0, 5, 8, 9, 19, 21]
 else .alpha [2] [0, 5, 8, 9, 20, 21]))))
 else (bif Nat.ble i 4641 then (bif Nat.ble i 4638 then (bif Nat.ble i 4636 then .alpha [2] [0, 5, 8, 19, 20, 21]
 else (bif Nat.ble i 4637 then .alpha [2] [0, 5, 8, 19, 20, 22]
 else .alpha [2] [0, 5, 8, 20, 21, 22]))
 else (bif Nat.ble i 4639 then .alpha [2] [0, 5, 9, 19, 20, 21]
 else (bif Nat.ble i 4640 then .alpha [2] [0, 5, 9, 20, 21, 22]
 else .alpha [2] [0, 5, 10, 19, 20, 21])))
 else (bif Nat.ble i 4644 then (bif Nat.ble i 4642 then .alpha [2] [0, 5, 10, 20, 21, 22]
 else (bif Nat.ble i 4643 then .alpha [2] [0, 5, 19, 20, 21, 22]
 else .alpha [2] [0, 6, 7, 8, 19, 20]))
 else (bif Nat.ble i 4645 then .alpha [2] [0, 6, 7, 8, 19, 21]
 else (bif Nat.ble i 4646 then .alpha [2] [0, 6, 7, 8, 20, 21]
 else .alpha [2] [0, 6, 7, 8, 21, 22])))))
 else (bif Nat.ble i 4659 then (bif Nat.ble i 4653 then (bif Nat.ble i 4650 then (bif Nat.ble i 4648 then .alpha [2] [0, 6, 7, 19, 20, 21]
 else (bif Nat.ble i 4649 then .alpha [2] [0, 6, 7, 20, 21, 22]
 else .alpha [2] [0, 6, 8, 19, 20, 21]))
 else (bif Nat.ble i 4651 then .alpha [2] [0, 6, 8, 20, 21, 22]
 else (bif Nat.ble i 4652 then .alpha [2] [0, 6, 9, 19, 20, 21]
 else .alpha [2] [0, 6, 10, 19, 20, 21])))
 else (bif Nat.ble i 4656 then (bif Nat.ble i 4654 then .alpha [2] [0, 6, 10, 20, 21, 22]
 else (bif Nat.ble i 4655 then .alpha [2] [0, 6, 19, 20, 21, 22]
 else .alpha [2] [0, 7, 8, 9, 19, 20]))
 else (bif Nat.ble i 4657 then .alpha [2] [0, 7, 8, 19, 20, 21]
 else (bif Nat.ble i 4658 then .alpha [2] [0, 7, 9, 19, 20, 21]
 else .alpha [2] [0, 7, 9, 19, 21, 22]))))
 else (bif Nat.ble i 4665 then (bif Nat.ble i 4662 then (bif Nat.ble i 4660 then .alpha [2] [0, 7, 10, 19, 20, 21]
 else (bif Nat.ble i 4661 then .alpha [2] [0, 7, 19, 20, 21, 22]
 else .alpha [2] [0, 8, 9, 19, 21, 22]))
 else (bif Nat.ble i 4663 then .alpha [2] [0, 8, 19, 20, 21, 22]
 else (bif Nat.ble i 4664 then .alpha [2] [0, 9, 10, 19, 20, 21]
 else .alpha [2] [0, 9, 10, 20, 21, 22])))
 else (bif Nat.ble i 4668 then (bif Nat.ble i 4666 then .alpha [2] [0, 9, 19, 20, 21, 22]
 else (bif Nat.ble i 4667 then .alpha [2] [0, 10, 19, 20, 21, 22]
 else .alpha [2] [1, 2, 3, 4, 19, 21]))
 else (bif Nat.ble i 4669 then .alpha [2] [1, 2, 3, 4, 20, 21]
 else (bif Nat.ble i 4670 then .alpha [2] [1, 2, 3, 5, 19, 21]
 else .alpha [2] [1, 2, 3, 5, 21, 22]))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 4695 then (bif Nat.ble i 4683 then (bif Nat.ble i 4677 then (bif Nat.ble i 4674 then (bif Nat.ble i 4672 then .alpha [2] [1, 2, 3, 6, 19, 21]
 else (bif Nat.ble i 4673 then .alpha [2] [1, 2, 3, 6, 19, 22]
 else .alpha [2] [1, 2, 3, 6, 20, 21]))
 else (bif Nat.ble i 4675 then .alpha [2] [1, 2, 3, 6, 21, 22]
 else (bif Nat.ble i 4676 then .alpha [2] [1, 2, 3, 7, 19, 21]
 else .alpha [2] [1, 2, 3, 7, 19, 22])))
 else (bif Nat.ble i 4680 then (bif Nat.ble i 4678 then .alpha [2] [1, 2, 3, 7, 21, 22]
 else (bif Nat.ble i 4679 then .alpha [2] [1, 2, 3, 8, 19, 21]
 else .alpha [2] [1, 2, 3, 8, 19, 22]))
 else (bif Nat.ble i 4681 then .alpha [2] [1, 2, 3, 9, 19, 21]
 else (bif Nat.ble i 4682 then .alpha [2] [1, 2, 3, 9, 19, 22]
 else .alpha [2] [1, 2, 3, 9, 21, 22]))))
 else (bif Nat.ble i 4689 then (bif Nat.ble i 4686 then (bif Nat.ble i 4684 then .alpha [2] [1, 2, 3, 10, 19, 21]
 else (bif Nat.ble i 4685 then .alpha [2] [1, 2, 3, 10, 21, 22]
 else .alpha [2] [1, 2, 3, 19, 20, 21]))
 else (bif Nat.ble i 4687 then .alpha [2] [1, 2, 3, 19, 21, 22]
 else (bif Nat.ble i 4688 then .alpha [2] [1, 2, 4, 7, 19, 21]
 else .alpha [2] [1, 2, 4, 7, 19, 22])))
 else (bif Nat.ble i 4692 then (bif Nat.ble i 4690 then .alpha [2] [1, 2, 4, 7, 20, 21]
 else (bif Nat.ble i 4691 then .alpha [2] [1, 2, 4, 7, 21, 22]
 else .alpha [2] [1, 2, 4, 8, 19, 21]))
 else (bif Nat.ble i 4693 then .alpha [2] [1, 2, 4, 8, 19, 22]
 else (bif Nat.ble i 4694 then .alpha [2] [1, 2, 4, 8, 20, 21]
 else .alpha [2] [1, 2, 4, 8, 20, 22])))))
 else (bif Nat.ble i 4707 then (bif Nat.ble i 4701 then (bif Nat.ble i 4698 then (bif Nat.ble i 4696 then .alpha [2] [1, 2, 4, 8, 21, 22]
 else (bif Nat.ble i 4697 then .alpha [2] [1, 2, 4, 9, 19, 21]
 else .alpha [2] [1, 2, 4, 9, 19, 22]))
 else (bif Nat.ble i 4699 then .alpha [2] [1, 2, 4, 9, 20, 21]
 else (bif Nat.ble i 4700 then .alpha [2] [1, 2, 4, 9, 20, 22]
 else .alpha [2] [1, 2, 4, 9, 21, 22])))
 else (bif Nat.ble i 4704 then (bif Nat.ble i 4702 then .alpha [2] [1, 2, 4, 10, 19, 21]
 else (bif Nat.ble i 4703 then .alpha [2] [1, 2, 4, 10, 19, 22]
 else .alpha [2] [1, 2, 4, 10, 20, 21]))
 else (bif Nat.ble i 4705 then .alpha [2] [1, 2, 4, 10, 20, 22]
 else (bif Nat.ble i 4706 then .alpha [2] [1, 2, 4, 10, 21, 22]
 else .alpha [2] [1, 2, 4, 19, 20, 21]))))
 else (bif Nat.ble i 4713 then (bif Nat.ble i 4710 then (bif Nat.ble i 4708 then .alpha [2] [1, 2, 4, 19, 21, 22]
 else (bif Nat.ble i 4709 then .alpha [2] [1, 2, 5, 6, 21, 22]
 else .alpha [2] [1, 2, 5, 7, 19, 21]))
 else (bif Nat.ble i 4711 then .alpha [2] [1, 2, 5, 7, 20, 21]
 else (bif Nat.ble i 4712 then .alpha [2] [1, 2, 5, 7, 21, 22]
 else .alpha [2] [1, 2, 5, 8, 19, 21])))
 else (bif Nat.ble i 4716 then (bif Nat.ble i 4714 then .alpha [2] [1, 2, 5, 8, 19, 22]
 else (bif Nat.ble i 4715 then .alpha [2] [1, 2, 5, 9, 19, 21]
 else .alpha [2] [1, 2, 5, 9, 20, 21]))
 else (bif Nat.ble i 4717 then .alpha [2] [1, 2, 5, 10, 19, 21]
 else (bif Nat.ble i 4718 then .alpha [2] [1, 2, 5, 10, 20, 21]
 else .alpha [2] [1, 2, 5, 10, 21, 22]))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 4743 then (bif Nat.ble i 4731 then (bif Nat.ble i 4725 then (bif Nat.ble i 4722 then (bif Nat.ble i 4720 then .alpha [2] [1, 2, 5, 19, 20, 21]
 else (bif Nat.ble i 4721 then .alpha [2] [1, 2, 5, 19, 21, 22]
 else .alpha [2] [1, 2, 6, 7, 19, 21]))
 else (bif Nat.ble i 4723 then .alpha [2] [1, 2, 6, 7, 20, 21]
 else (bif Nat.ble i 4724 then .alpha [2] [1, 2, 6, 7, 21, 22]
 else .alpha [2] [1, 2, 6, 8, 19, 21])))
 else (bif Nat.ble i 4728 then (bif Nat.ble i 4726 then .alpha [2] [1, 2, 6, 8, 19, 22]
 else (bif Nat.ble i 4727 then .alpha [2] [1, 2, 6, 8, 20, 21]
 else .alpha [2] [1, 2, 6, 8, 21, 22]))
 else (bif Nat.ble i 4729 then .alpha [2] [1, 2, 6, 9, 19, 20]
 else (bif Nat.ble i 4730 then .alpha [2] [1, 2, 6, 9, 19, 21]
 else .alpha [2] [1, 2, 6, 9, 21, 22]))))
 else (bif Nat.ble i 4737 then (bif Nat.ble i 4734 then (bif Nat.ble i 4732 then .alpha [2] [1, 2, 6, 10, 19, 20]
 else (bif Nat.ble i 4733 then .alpha [2] [1, 2, 6, 10, 19, 21]
 else .alpha [2] [1, 2, 6, 10, 20, 21]))
 else (bif Nat.ble i 4735 then .alpha [2] [1, 2, 6, 10, 20, 22]
 else (bif Nat.ble i 4736 then .alpha [2] [1, 2, 6, 10, 21, 22]
 else .alpha [2] [1, 2, 6, 19, 20, 21])))
 else (bif Nat.ble i 4740 then (bif Nat.ble i 4738 then .alpha [2] [1, 2, 6, 19, 21, 22]
 else (bif Nat.ble i 4739 then .alpha [2] [1, 2, 7, 8, 19, 20]
 else .alpha [2] [1, 2, 7, 8, 19, 21]))
 else (bif Nat.ble i 4741 then .alpha [2] [1, 2, 7, 8, 19, 22]
 else (bif Nat.ble i 4742 then .alpha [2] [1, 2, 7, 8, 20, 21]
 else .alpha [2] [1, 2, 7, 8, 20, 22])))))
 else (bif Nat.ble i 4755 then (bif Nat.ble i 4749 then (bif Nat.ble i 4746 then (bif Nat.ble i 4744 then .alpha [2] [1, 2, 7, 8, 21, 22]
 else (bif Nat.ble i 4745 then .alpha [2] [1, 2, 7, 9, 19, 21]
 else .alpha [2] [1, 2, 7, 9, 19, 22]))
 else (bif Nat.ble i 4747 then .alpha [2] [1, 2, 7, 9, 20, 21]
 else (bif Nat.ble i 4748 then .alpha [2] [1, 2, 7, 9, 21, 22]
 else .alpha [2] [1, 2, 7, 10, 19, 21])))
 else (bif Nat.ble i 4752 then (bif Nat.ble i 4750 then .alpha [2] [1, 2, 7, 10, 19, 22]
 else (bif Nat.ble i 4751 then .alpha [2] [1, 2, 7, 10, 20, 21]
 else .alpha [2] [1, 2, 7, 10, 21, 22]))
 else (bif Nat.ble i 4753 then .alpha [2] [1, 2, 7, 19, 20, 21]
 else (bif Nat.ble i 4754 then .alpha [2] [1, 2, 7, 19, 20, 22]
 else .alpha [2] [1, 2, 7, 19, 21, 22]))))
 else (bif Nat.ble i 4761 then (bif Nat.ble i 4758 then (bif Nat.ble i 4756 then .alpha [2] [1, 2, 7, 20, 21, 22]
 else (bif Nat.ble i 4757 then .alpha [2] [1, 2, 8, 9, 19, 21]
 else .alpha [2] [1, 2, 8, 9, 20, 21]))
 else (bif Nat.ble i 4759 then .alpha [2] [1, 2, 8, 9, 21, 22]
 else (bif Nat.ble i 4760 then .alpha [2] [1, 2, 8, 10, 19, 21]
 else .alpha [2] [1, 2, 8, 10, 19, 22])))
 else (bif Nat.ble i 4764 then (bif Nat.ble i 4762 then .alpha [2] [1, 2, 8, 10, 20, 21]
 else (bif Nat.ble i 4763 then .alpha [2] [1, 2, 8, 10, 20, 22]
 else .alpha [2] [1, 2, 8, 10, 21, 22]))
 else (bif Nat.ble i 4765 then .alpha [2] [1, 2, 8, 19, 20, 21]
 else (bif Nat.ble i 4766 then .alpha [2] [1, 2, 8, 19, 20, 22]
 else .alpha [2] [1, 2, 8, 19, 21, 22]))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 4791 then (bif Nat.ble i 4779 then (bif Nat.ble i 4773 then (bif Nat.ble i 4770 then (bif Nat.ble i 4768 then .alpha [2] [1, 2, 8, 20, 21, 22]
 else (bif Nat.ble i 4769 then .alpha [2] [1, 2, 9, 10, 19, 20]
 else .alpha [2] [1, 2, 9, 10, 19, 21]))
 else (bif Nat.ble i 4771 then .alpha [2] [1, 2, 9, 10, 19, 22]
 else (bif Nat.ble i 4772 then .alpha [2] [1, 2, 9, 10, 20, 21]
 else .alpha [2] [1, 2, 9, 10, 21, 22])))
 else (bif Nat.ble i 4776 then (bif Nat.ble i 4774 then .alpha [2] [1, 2, 9, 19, 20, 21]
 else (bif Nat.ble i 4775 then .alpha [2] [1, 2, 9, 19, 21, 22]
 else .alpha [2] [1, 2, 10, 19, 20, 21]))
 else (bif Nat.ble i 4777 then .alpha [2] [1, 2, 10, 19, 21, 22]
 else (bif Nat.ble i 4778 then .alpha [2] [1, 2, 19, 20, 21, 22]
 else .alpha [2] [1, 3, 4, 6, 19, 21]))))
 else (bif Nat.ble i 4785 then (bif Nat.ble i 4782 then (bif Nat.ble i 4780 then .alpha [2] [1, 3, 4, 6, 20, 22]
 else (bif Nat.ble i 4781 then .alpha [2] [1, 3, 4, 7, 19, 21]
 else .alpha [2] [1, 3, 4, 7, 19, 22]))
 else (bif Nat.ble i 4783 then .alpha [2] [1, 3, 4, 7, 20, 21]
 else (bif Nat.ble i 4784 then .alpha [2] [1, 3, 4, 8, 19, 21]
 else .alpha [2] [1, 3, 4, 8, 21, 22])))
 else (bif Nat.ble i 4788 then (bif Nat.ble i 4786 then .alpha [2] [1, 3, 4, 9, 19, 21]
 else (bif Nat.ble i 4787 then .alpha [2] [1, 3, 4, 9, 20, 21]
 else .alpha [2] [1, 3, 4, 9, 21, 22]))
 else (bif Nat.ble i 4789 then .alpha [2] [1, 3, 4, 10, 19, 21]
 else (bif Nat.ble i 4790 then .alpha [2] [1, 3, 4, 10, 20, 21]
 else .alpha [2] [1, 3, 4, 10, 21, 22])))))
 else (bif Nat.ble i 4803 then (bif Nat.ble i 4797 then (bif Nat.ble i 4794 then (bif Nat.ble i 4792 then .alpha [2] [1, 3, 4, 19, 20, 21]
 else (bif Nat.ble i 4793 then .alpha [2] [1, 3, 4, 19, 20, 22]
 else .alpha [2] [1, 3, 5, 6, 19, 21]))
 else (bif Nat.ble i 4795 then .alpha [2] [1, 3, 5, 6, 21, 22]
 else (bif Nat.ble i 4796 then .alpha [2] [1, 3, 5, 7, 19, 21]
 else .alpha [2] [1, 3, 5, 7, 19, 22])))
 else (bif Nat.ble i 4800 then (bif Nat.ble i 4798 then .alpha [2] [1, 3, 5, 7, 20, 21]
 else (bif Nat.ble i 4799 then .alpha [2] [1, 3, 5, 7, 21, 22]
 else .alpha [2] [1, 3, 5, 8, 19, 20]))
 else (bif Nat.ble i 4801 then .alpha [2] [1, 3, 5, 8, 19, 21]
 else (bif Nat.ble i 4802 then .alpha [2] [1, 3, 5, 8, 19, 22]
 else .alpha [2] [1, 3, 5, 8, 20, 21]))))
 else (bif Nat.ble i 4809 then (bif Nat.ble i 4806 then (bif Nat.ble i 4804 then .alpha [2] [1, 3, 5, 9, 19, 20]
 else (bif Nat.ble i 4805 then .alpha [2] [1, 3, 5, 9, 19, 21]
 else .alpha [2] [1, 3, 5, 9, 19, 22]))
 else (bif Nat.ble i 4807 then .alpha [2] [1, 3, 5, 9, 20, 21]
 else (bif Nat.ble i 4808 then .alpha [2] [1, 3, 5, 9, 21, 22]
 else .alpha [2] [1, 3, 5, 10, 19, 21])))
 else (bif Nat.ble i 4812 then (bif Nat.ble i 4810 then .alpha [2] [1, 3, 5, 10, 19, 22]
 else (bif Nat.ble i 4811 then .alpha [2] [1, 3, 5, 10, 20, 21]
 else .alpha [2] [1, 3, 5, 10, 20, 22]))
 else (bif Nat.ble i 4813 then .alpha [2] [1, 3, 5, 10, 21, 22]
 else (bif Nat.ble i 4814 then .alpha [2] [1, 3, 5, 19, 21, 22]
 else .alpha [2] [1, 3, 5, 20, 21, 22]))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 4839 then (bif Nat.ble i 4827 then (bif Nat.ble i 4821 then (bif Nat.ble i 4818 then (bif Nat.ble i 4816 then .alpha [2] [1, 3, 6, 7, 19, 21]
 else (bif Nat.ble i 4817 then .alpha [2] [1, 3, 6, 7, 19, 22]
 else .alpha [2] [1, 3, 6, 7, 20, 21]))
 else (bif Nat.ble i 4819 then .alpha [2] [1, 3, 6, 7, 21, 22]
 else (bif Nat.ble i 4820 then .alpha [2] [1, 3, 6, 8, 19, 21]
 else .alpha [2] [1, 3, 6, 8, 19, 22])))
 else (bif Nat.ble i 4824 then (bif Nat.ble i 4822 then .alpha [2] [1, 3, 6, 8, 20, 21]
 else (bif Nat.ble i 4823 then .alpha [2] [1, 3, 6, 8, 20, 22]
 else .alpha [2] [1, 3, 6, 8, 21, 22]))
 else (bif Nat.ble i 4825 then .alpha [2] [1, 3, 6, 9, 19, 22]
 else (bif Nat.ble i 4826 then .alpha [2] [1, 3, 6, 9, 20, 21]
 else .alpha [2] [1, 3, 6, 9, 20, 22]))))
 else (bif Nat.ble i 4833 then (bif Nat.ble i 4830 then (bif Nat.ble i 4828 then .alpha [2] [1, 3, 6, 10, 19, 21]
 else (bif Nat.ble i 4829 then .alpha [2] [1, 3, 6, 10, 19, 22]
 else .alpha [2] [1, 3, 6, 10, 20, 21]))
 else (bif Nat.ble i 4831 then .alpha [2] [1, 3, 6, 10, 21, 22]
 else (bif Nat.ble i 4832 then .alpha [2] [1, 3, 6, 19, 20, 21]
 else .alpha [2] [1, 3, 6, 19, 20, 22])))
 else (bif Nat.ble i 4836 then (bif Nat.ble i 4834 then .alpha [2] [1, 3, 6, 19, 21, 22]
 else (bif Nat.ble i 4835 then .alpha [2] [1, 3, 7, 8, 19, 20]
 else .alpha [2] [1, 3, 7, 8, 19, 21]))
 else (bif Nat.ble i 4837 then .alpha [2] [1, 3, 7, 8, 19, 22]
 else (bif Nat.ble i 4838 then .alpha [2] [1, 3, 7, 8, 20, 21]
 else .alpha [2] [1, 3, 7, 8, 20, 22])))))
 else (bif Nat.ble i 4851 then (bif Nat.ble i 4845 then (bif Nat.ble i 4842 then (bif Nat.ble i 4840 then .alpha [2] [1, 3, 7, 8, 21, 22]
 else (bif Nat.ble i 4841 then .alpha [2] [1, 3, 7, 9, 19, 20]
 else .alpha [2] [1, 3, 7, 9, 19, 21]))
 else (bif Nat.ble i 4843 then .alpha [2] [1, 3, 7, 9, 19, 22]
 else (bif Nat.ble i 4844 then .alpha [2] [1, 3, 7, 9, 20, 21]
 else .alpha [2] [1, 3, 7, 9, 21, 22])))
 else (bif Nat.ble i 4848 then (bif Nat.ble i 4846 then .alpha [2] [1, 3, 7, 10, 19, 21]
 else (bif Nat.ble i 4847 then .alpha [2] [1, 3, 7, 10, 19, 22]
 else .alpha [2] [1, 3, 7, 10, 20, 21]))
 else (bif Nat.ble i 4849 then .alpha [2] [1, 3, 7, 10, 21, 22]
 else (bif Nat.ble i 4850 then .alpha [2] [1, 3, 7, 19, 20, 21]
 else .alpha [2] [1, 3, 7, 19, 20, 22]))))
 else (bif Nat.ble i 4857 then (bif Nat.ble i 4854 then (bif Nat.ble i 4852 then .alpha [2] [1, 3, 7, 19, 21, 22]
 else (bif Nat.ble i 4853 then .alpha [2] [1, 3, 7, 20, 21, 22]
 else .alpha [2] [1, 3, 8, 9, 19, 20]))
 else (bif Nat.ble i 4855 then .alpha [2] [1, 3, 8, 9, 19, 21]
 else (bif Nat.ble i 4856 then .alpha [2] [1, 3, 8, 9, 19, 22]
 else .alpha [2] [1, 3, 8, 9, 20, 22])))
 else (bif Nat.ble i 4860 then (bif Nat.ble i 4858 then .alpha [2] [1, 3, 8, 9, 21, 22]
 else (bif Nat.ble i 4859 then .alpha [2] [1, 3, 8, 10, 19, 21]
 else .alpha [2] [1, 3, 8, 10, 19, 22]))
 else (bif Nat.ble i 4861 then .alpha [2] [1, 3, 8, 10, 20, 21]
 else (bif Nat.ble i 4862 then .alpha [2] [1, 3, 8, 10, 20, 22]
 else .alpha [2] [1, 3, 8, 19, 21, 22]))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 4887 then (bif Nat.ble i 4875 then (bif Nat.ble i 4869 then (bif Nat.ble i 4866 then (bif Nat.ble i 4864 then .alpha [2] [1, 3, 8, 20, 21, 22]
 else (bif Nat.ble i 4865 then .alpha [2] [1, 3, 9, 10, 19, 21]
 else .alpha [2] [1, 3, 9, 10, 21, 22]))
 else (bif Nat.ble i 4867 then .alpha [2] [1, 3, 9, 19, 20, 22]
 else (bif Nat.ble i 4868 then .alpha [2] [1, 3, 9, 19, 21, 22]
 else .alpha [2] [1, 3, 9, 20, 21, 22])))
 else (bif Nat.ble i 4872 then (bif Nat.ble i 4870 then .alpha [2] [1, 3, 10, 19, 20, 21]
 else (bif Nat.ble i 4871 then .alpha [2] [1, 3, 10, 19, 21, 22]
 else .alpha [2] [1, 3, 10, 20, 21, 22]))
 else (bif Nat.ble i 4873 then .alpha [2] [1, 3, 19, 20, 21, 22]
 else (bif Nat.ble i 4874 then .alpha [2] [1, 4, 5, 7, 19, 22]
 else .alpha [2] [1, 4, 5, 8, 19, 21]))))
 else (bif Nat.ble i 4881 then (bif Nat.ble i 4878 then (bif Nat.ble i 4876 then .alpha [2] [1, 4, 5, 8, 19, 22]
 else (bif Nat.ble i 4877 then .alpha [2] [1, 4, 5, 8, 20, 21]
 else .alpha [2] [1, 4, 5, 8, 20, 22]))
 else (bif Nat.ble i 4879 then .alpha [2] [1, 4, 5, 8, 21, 22]
 else (bif Nat.ble i 4880 then .alpha [2] [1, 4, 5, 9, 19, 20]
 else .alpha [2] [1, 4, 5, 9, 19, 22])))
 else (bif Nat.ble i 4884 then (bif Nat.ble i 4882 then .alpha [2] [1, 4, 5, 9, 20, 21]
 else (bif Nat.ble i 4883 then .alpha [2] [1, 4, 5, 9, 20, 22]
 else .alpha [2] [1, 4, 5, 9, 21, 22]))
 else (bif Nat.ble i 4885 then .alpha [2] [1, 4, 5, 10, 19, 20]
 else (bif Nat.ble i 4886 then .alpha [2] [1, 4, 5, 10, 19, 21]
 else .alpha [2] [1, 4, 5, 10, 19, 22])))))
 else (bif Nat.ble i 4899 then (bif Nat.ble i 4893 then (bif Nat.ble i 4890 then (bif Nat.ble i 4888 then .alpha [2] [1, 4, 5, 10, 20, 21]
 else (bif Nat.ble i 4889 then .alpha [2] [1, 4, 5, 10, 20, 22]
 else .alpha [2] [1, 4, 6, 7, 19, 21]))
 else (bif Nat.ble i 4891 then .alpha [2] [1, 4, 6, 7, 19, 22]
 else (bif Nat.ble i 4892 then .alpha [2] [1, 4, 6, 7, 20, 21]
 else .alpha [2] [1, 4, 6, 7, 21, 22])))
 else (bif Nat.ble i 4896 then (bif Nat.ble i 4894 then .alpha [2] [1, 4, 6, 8, 19, 21]
 else (bif Nat.ble i 4895 then .alpha [2] [1, 4, 6, 8, 19, 22]
 else .alpha [2] [1, 4, 6, 8, 20, 21]))
 else (bif Nat.ble i 4897 then .alpha [2] [1, 4, 6, 8, 20, 22]
 else (bif Nat.ble i 4898 then .alpha [2] [1, 4, 6, 8, 21, 22]
 else .alpha [2] [1, 4, 6, 9, 19, 21]))))
 else (bif Nat.ble i 4905 then (bif Nat.ble i 4902 then (bif Nat.ble i 4900 then .alpha [2] [1, 4, 6, 9, 20, 21]
 else (bif Nat.ble i 4901 then .alpha [2] [1, 4, 6, 10, 19, 20]
 else .alpha [2] [1, 4, 6, 10, 20, 21]))
 else (bif Nat.ble i 4903 then .alpha [2] [1, 4, 6, 10, 20, 22]
 else (bif Nat.ble i 4904 then .alpha [2] [1, 4, 6, 10, 21, 22]
 else .alpha [2] [1, 4, 6, 19, 20, 21])))
 else (bif Nat.ble i 4908 then (bif Nat.ble i 4906 then .alpha [2] [1, 4, 6, 19, 21, 22]
 else (bif Nat.ble i 4907 then .alpha [2] [1, 4, 7, 8, 19, 20]
 else .alpha [2] [1, 4, 7, 8, 19, 21]))
 else (bif Nat.ble i 4909 then .alpha [2] [1, 4, 7, 8, 19, 22]
 else (bif Nat.ble i 4910 then .alpha [2] [1, 4, 7, 8, 20, 21]
 else .alpha [2] [1, 4, 7, 8, 20, 22]))))))

private def why816 (i : Nat) : Reason :=
 (bif Nat.ble i 4935 then (bif Nat.ble i 4923 then (bif Nat.ble i 4917 then (bif Nat.ble i 4914 then (bif Nat.ble i 4912 then .alpha [2] [1, 4, 7, 8, 21, 22]
 else (bif Nat.ble i 4913 then .alpha [2] [1, 4, 7, 9, 19, 20]
 else .alpha [2] [1, 4, 7, 9, 19, 22]))
 else (bif Nat.ble i 4915 then .alpha [2] [1, 4, 7, 9, 20, 21]
 else (bif Nat.ble i 4916 then .alpha [2] [1, 4, 7, 9, 20, 22]
 else .alpha [2] [1, 4, 7, 9, 21, 22])))
 else (bif Nat.ble i 4920 then (bif Nat.ble i 4918 then .alpha [2] [1, 4, 7, 10, 19, 21]
 else (bif Nat.ble i 4919 then .alpha [2] [1, 4, 7, 10, 19, 22]
 else .alpha [2] [1, 4, 7, 10, 20, 21]))
 else (bif Nat.ble i 4921 then .alpha [2] [1, 4, 7, 10, 20, 22]
 else (bif Nat.ble i 4922 then .alpha [2] [1, 4, 7, 10, 21, 22]
 else .alpha [2] [1, 4, 7, 19, 20, 21]))))
 else (bif Nat.ble i 4929 then (bif Nat.ble i 4926 then (bif Nat.ble i 4924 then .alpha [2] [1, 4, 7, 19, 21, 22]
 else (bif Nat.ble i 4925 then .alpha [2] [1, 4, 8, 9, 19, 20]
 else .alpha [2] [1, 4, 8, 9, 19, 21]))
 else (bif Nat.ble i 4927 then .alpha [2] [1, 4, 8, 9, 19, 22]
 else (bif Nat.ble i 4928 then .alpha [2] [1, 4, 8, 9, 20, 21]
 else .alpha [2] [1, 4, 8, 9, 20, 22])))
 else (bif Nat.ble i 4932 then (bif Nat.ble i 4930 then .alpha [2] [1, 4, 8, 9, 21, 22]
 else (bif Nat.ble i 4931 then .alpha [2] [1, 4, 8, 10, 19, 21]
 else .alpha [2] [1, 4, 8, 10, 19, 22]))
 else (bif Nat.ble i 4933 then .alpha [2] [1, 4, 8, 10, 20, 21]
 else (bif Nat.ble i 4934 then .alpha [2] [1, 4, 8, 10, 20, 22]
 else .alpha [2] [1, 4, 8, 10, 21, 22])))))
 else (bif Nat.ble i 4947 then (bif Nat.ble i 4941 then (bif Nat.ble i 4938 then (bif Nat.ble i 4936 then .alpha [2] [1, 4, 8, 19, 21, 22]
 else (bif Nat.ble i 4937 then .alpha [2] [1, 4, 8, 20, 21, 22]
 else .alpha [2] [1, 4, 9, 10, 19, 22]))
 else (bif Nat.ble i 4939 then .alpha [2] [1, 4, 9, 10, 20, 21]
 else (bif Nat.ble i 4940 then .alpha [2] [1, 4, 9, 10, 21, 22]
 else .alpha [2] [1, 4, 9, 19, 20, 21])))
 else (bif Nat.ble i 4944 then (bif Nat.ble i 4942 then .alpha [2] [1, 4, 9, 19, 20, 22]
 else (bif Nat.ble i 4943 then .alpha [2] [1, 4, 9, 19, 21, 22]
 else .alpha [2] [1, 4, 9, 20, 21, 22]))
 else (bif Nat.ble i 4945 then .alpha [2] [1, 4, 10, 19, 20, 21]
 else (bif Nat.ble i 4946 then .alpha [2] [1, 4, 10, 19, 20, 22]
 else .alpha [2] [1, 4, 10, 19, 21, 22]))))
 else (bif Nat.ble i 4953 then (bif Nat.ble i 4950 then (bif Nat.ble i 4948 then .alpha [2] [1, 4, 10, 20, 21, 22]
 else (bif Nat.ble i 4949 then .alpha [2] [1, 4, 19, 20, 21, 22]
 else .alpha [2] [1, 5, 6, 7, 19, 21]))
 else (bif Nat.ble i 4951 then .alpha [2] [1, 5, 6, 7, 19, 22]
 else (bif Nat.ble i 4952 then .alpha [2] [1, 5, 6, 7, 20, 21]
 else .alpha [2] [1, 5, 6, 8, 19, 22])))
 else (bif Nat.ble i 4956 then (bif Nat.ble i 4954 then .alpha [2] [1, 5, 6, 8, 20, 21]
 else (bif Nat.ble i 4955 then .alpha [2] [1, 5, 6, 8, 20, 22]
 else .alpha [2] [1, 5, 6, 19, 21, 22]))
 else (bif Nat.ble i 4957 then .alpha [2] [1, 5, 7, 8, 19, 21]
 else (bif Nat.ble i 4958 then .alpha [2] [1, 5, 7, 8, 20, 21]
 else .alpha [2] [1, 5, 7, 8, 20, 22]))))))

private def why864 (i : Nat) : Reason :=
 (bif Nat.ble i 4983 then (bif Nat.ble i 4971 then (bif Nat.ble i 4965 then (bif Nat.ble i 4962 then (bif Nat.ble i 4960 then .alpha [2] [1, 5, 7, 8, 21, 22]
 else (bif Nat.ble i 4961 then .alpha [2] [1, 5, 7, 9, 19, 21]
 else .alpha [2] [1, 5, 7, 9, 19, 22]))
 else (bif Nat.ble i 4963 then .alpha [2] [1, 5, 7, 9, 20, 21]
 else (bif Nat.ble i 4964 then .alpha [2] [1, 5, 7, 9, 20, 22]
 else .alpha [2] [1, 5, 7, 9, 21, 22])))
 else (bif Nat.ble i 4968 then (bif Nat.ble i 4966 then .alpha [2] [1, 5, 7, 10, 20, 21]
 else (bif Nat.ble i 4967 then .alpha [2] [1, 5, 7, 10, 21, 22]
 else .alpha [2] [1, 5, 7, 19, 20, 22]))
 else (bif Nat.ble i 4969 then .alpha [2] [1, 5, 7, 19, 21, 22]
 else (bif Nat.ble i 4970 then .alpha [2] [1, 5, 7, 20, 21, 22]
 else .alpha [2] [1, 5, 8, 9, 19, 20]))))
 else (bif Nat.ble i 4977 then (bif Nat.ble i 4974 then (bif Nat.ble i 4972 then .alpha [2] [1, 5, 8, 9, 19, 21]
 else (bif Nat.ble i 4973 then .alpha [2] [1, 5, 8, 9, 19, 22]
 else .alpha [2] [1, 5, 8, 9, 20, 21]))
 else (bif Nat.ble i 4975 then .alpha [2] [1, 5, 8, 9, 20, 22]
 else (bif Nat.ble i 4976 then .alpha [2] [1, 5, 8, 9, 21, 22]
 else .alpha [2] [1, 5, 8, 10, 20, 21])))
 else (bif Nat.ble i 4980 then (bif Nat.ble i 4978 then .alpha [2] [1, 5, 8, 19, 21, 22]
 else (bif Nat.ble i 4979 then .alpha [2] [1, 5, 9, 10, 19, 20]
 else .alpha [2] [1, 5, 9, 10, 19, 21]))
 else (bif Nat.ble i 4981 then .alpha [2] [1, 5, 9, 10, 19, 22]
 else (bif Nat.ble i 4982 then .alpha [2] [1, 5, 9, 10, 20, 21]
 else .alpha [2] [1, 5, 9, 10, 20, 22])))))
 else (bif Nat.ble i 4995 then (bif Nat.ble i 4989 then (bif Nat.ble i 4986 then (bif Nat.ble i 4984 then .alpha [2] [1, 5, 9, 10, 21, 22]
 else (bif Nat.ble i 4985 then .alpha [2] [1, 5, 9, 19, 20, 22]
 else .alpha [2] [1, 5, 9, 19, 21, 22]))
 else (bif Nat.ble i 4987 then .alpha [2] [1, 5, 9, 20, 21, 22]
 else (bif Nat.ble i 4988 then .alpha [2] [1, 5, 10, 19, 20, 21]
 else .alpha [2] [1, 5, 10, 19, 20, 22])))
 else (bif Nat.ble i 4992 then (bif Nat.ble i 4990 then .alpha [2] [1, 5, 10, 19, 21, 22]
 else (bif Nat.ble i 4991 then .alpha [2] [1, 5, 10, 20, 21, 22]
 else .alpha [2] [1, 5, 19, 20, 21, 22]))
 else (bif Nat.ble i 4993 then .alpha [2] [1, 6, 7, 8, 19, 22]
 else (bif Nat.ble i 4994 then .alpha [2] [1, 6, 7, 8, 20, 21]
 else .alpha [2] [1, 6, 7, 8, 21, 22]))))
 else (bif Nat.ble i 5001 then (bif Nat.ble i 4998 then (bif Nat.ble i 4996 then .alpha [2] [1, 6, 7, 9, 19, 21]
 else (bif Nat.ble i 4997 then .alpha [2] [1, 6, 7, 9, 19, 22]
 else .alpha [2] [1, 6, 7, 9, 20, 21]))
 else (bif Nat.ble i 4999 then .alpha [2] [1, 6, 7, 10, 19, 22]
 else (bif Nat.ble i 5000 then .alpha [2] [1, 6, 7, 10, 21, 22]
 else .alpha [2] [1, 6, 7, 19, 21, 22])))
 else (bif Nat.ble i 5004 then (bif Nat.ble i 5002 then .alpha [2] [1, 6, 7, 20, 21, 22]
 else (bif Nat.ble i 5003 then .alpha [2] [1, 6, 8, 9, 19, 21]
 else .alpha [2] [1, 6, 8, 9, 20, 21]))
 else (bif Nat.ble i 5005 then .alpha [2] [1, 6, 8, 9, 21, 22]
 else (bif Nat.ble i 5006 then .alpha [2] [1, 6, 8, 19, 21, 22]
 else .alpha [2] [1, 6, 8, 20, 21, 22]))))))

private def why912 (i : Nat) : Reason :=
 (bif Nat.ble i 5031 then (bif Nat.ble i 5019 then (bif Nat.ble i 5013 then (bif Nat.ble i 5010 then (bif Nat.ble i 5008 then .alpha [2] [1, 6, 9, 19, 20, 21]
 else (bif Nat.ble i 5009 then .alpha [2] [1, 6, 9, 19, 20, 22]
 else .alpha [2] [1, 6, 9, 19, 21, 22]))
 else (bif Nat.ble i 5011 then .alpha [2] [1, 6, 10, 19, 21, 22]
 else (bif Nat.ble i 5012 then .alpha [2] [1, 6, 10, 20, 21, 22]
 else .alpha [2] [1, 7, 8, 10, 19, 21])))
 else (bif Nat.ble i 5016 then (bif Nat.ble i 5014 then .alpha [2] [1, 7, 8, 10, 19, 22]
 else (bif Nat.ble i 5015 then .alpha [2] [1, 7, 8, 10, 20, 21]
 else .alpha [2] [1, 7, 8, 10, 21, 22]))
 else (bif Nat.ble i 5017 then .alpha [2] [1, 7, 8, 19, 21, 22]
 else (bif Nat.ble i 5018 then .alpha [2] [1, 7, 8, 20, 21, 22]
 else .alpha [2] [1, 7, 9, 10, 19, 21]))))
 else (bif Nat.ble i 5025 then (bif Nat.ble i 5022 then (bif Nat.ble i 5020 then .alpha [2] [1, 7, 9, 10, 19, 22]
 else (bif Nat.ble i 5021 then .alpha [2] [1, 7, 9, 10, 20, 21]
 else .alpha [2] [1, 7, 9, 10, 21, 22]))
 else (bif Nat.ble i 5023 then .alpha [2] [1, 7, 9, 19, 20, 21]
 else (bif Nat.ble i 5024 then .alpha [2] [1, 7, 9, 19, 21, 22]
 else .alpha [2] [1, 7, 9, 20, 21, 22])))
 else (bif Nat.ble i 5028 then (bif Nat.ble i 5026 then .alpha [2] [1, 7, 10, 19, 21, 22]
 else (bif Nat.ble i 5027 then .alpha [2] [1, 7, 10, 20, 21, 22]
 else .alpha [2] [1, 7, 19, 20, 21, 22]))
 else (bif Nat.ble i 5029 then .alpha [2] [1, 8, 9, 19, 20, 22]
 else (bif Nat.ble i 5030 then .alpha [2] [1, 8, 9, 19, 21, 22]
 else .alpha [2] [1, 8, 9, 20, 21, 22])))))
 else (bif Nat.ble i 5043 then (bif Nat.ble i 5037 then (bif Nat.ble i 5034 then (bif Nat.ble i 5032 then .alpha [2] [1, 8, 10, 19, 20, 22]
 else (bif Nat.ble i 5033 then .alpha [2] [1, 8, 10, 19, 21, 22]
 else .alpha [2] [1, 8, 10, 20, 21, 22]))
 else (bif Nat.ble i 5035 then .alpha [2] [1, 8, 19, 20, 21, 22]
 else (bif Nat.ble i 5036 then .alpha [2] [1, 9, 10, 19, 20, 21]
 else .alpha [2] [1, 9, 10, 19, 21, 22])))
 else (bif Nat.ble i 5040 then (bif Nat.ble i 5038 then .alpha [2] [1, 9, 10, 20, 21, 22]
 else (bif Nat.ble i 5039 then .alpha [2] [1, 9, 19, 20, 21, 22]
 else .alpha [2] [1, 10, 19, 20, 21, 22]))
 else (bif Nat.ble i 5041 then .alpha [2] [2, 3, 4, 5, 19, 22]
 else (bif Nat.ble i 5042 then .alpha [2] [2, 3, 4, 6, 20, 21]
 else .alpha [2] [2, 3, 4, 7, 19, 21]))))
 else (bif Nat.ble i 5049 then (bif Nat.ble i 5046 then (bif Nat.ble i 5044 then .alpha [2] [2, 3, 4, 7, 19, 22]
 else (bif Nat.ble i 5045 then .alpha [2] [2, 3, 4, 7, 20, 21]
 else .alpha [2] [2, 3, 4, 9, 19, 21]))
 else (bif Nat.ble i 5047 then .alpha [2] [2, 3, 4, 9, 19, 22]
 else (bif Nat.ble i 5048 then .alpha [2] [2, 3, 4, 9, 20, 21]
 else .alpha [2] [2, 3, 4, 9, 20, 22])))
 else (bif Nat.ble i 5052 then (bif Nat.ble i 5050 then .alpha [2] [2, 3, 4, 9, 21, 22]
 else (bif Nat.ble i 5051 then .alpha [2] [2, 3, 4, 10, 19, 21]
 else .alpha [2] [2, 3, 4, 10, 19, 22]))
 else (bif Nat.ble i 5053 then .alpha [2] [2, 3, 4, 10, 20, 21]
 else (bif Nat.ble i 5054 then .alpha [2] [2, 3, 4, 19, 20, 22]
 else .alpha [2] [2, 3, 5, 7, 19, 22]))))))

private def why960 (i : Nat) : Reason :=
 (bif Nat.ble i 5079 then (bif Nat.ble i 5067 then (bif Nat.ble i 5061 then (bif Nat.ble i 5058 then (bif Nat.ble i 5056 then .alpha [2] [2, 3, 5, 7, 20, 22]
 else (bif Nat.ble i 5057 then .alpha [2] [2, 3, 5, 8, 19, 22]
 else .alpha [2] [2, 3, 5, 8, 20, 22]))
 else (bif Nat.ble i 5059 then .alpha [2] [2, 3, 5, 9, 19, 22]
 else (bif Nat.ble i 5060 then .alpha [2] [2, 3, 5, 9, 20, 22]
 else .alpha [2] [2, 3, 5, 9, 21, 22])))
 else (bif Nat.ble i 5064 then (bif Nat.ble i 5062 then .alpha [2] [2, 3, 5, 10, 19, 21]
 else (bif Nat.ble i 5063 then .alpha [2] [2, 3, 5, 10, 19, 22]
 else .alpha [2] [2, 3, 5, 10, 20, 21]))
 else (bif Nat.ble i 5065 then .alpha [2] [2, 3, 5, 10, 20, 22]
 else (bif Nat.ble i 5066 then .alpha [2] [2, 3, 5, 10, 21, 22]
 else .alpha [2] [2, 3, 5, 19, 20, 22]))))
 else (bif Nat.ble i 5073 then (bif Nat.ble i 5070 then (bif Nat.ble i 5068 then .alpha [2] [2, 3, 5, 20, 21, 22]
 else (bif Nat.ble i 5069 then .alpha [2] [2, 3, 6, 7, 19, 20]
 else .alpha [2] [2, 3, 6, 7, 19, 21]))
 else (bif Nat.ble i 5071 then .alpha [2] [2, 3, 6, 7, 19, 22]
 else (bif Nat.ble i 5072 then .alpha [2] [2, 3, 6, 7, 20, 21]
 else .alpha [2] [2, 3, 6, 7, 20, 22])))
 else (bif Nat.ble i 5076 then (bif Nat.ble i 5074 then .alpha [2] [2, 3, 6, 7, 21, 22]
 else (bif Nat.ble i 5075 then .alpha [2] [2, 3, 6, 8, 19, 20]
 else .alpha [2] [2, 3, 6, 8, 19, 22]))
 else (bif Nat.ble i 5077 then .alpha [2] [2, 3, 6, 8, 20, 21]
 else (bif Nat.ble i 5078 then .alpha [2] [2, 3, 6, 8, 20, 22]
 else .alpha [2] [2, 3, 6, 8, 21, 22])))))
 else (bif Nat.ble i 5091 then (bif Nat.ble i 5085 then (bif Nat.ble i 5082 then (bif Nat.ble i 5080 then .alpha [2] [2, 3, 6, 9, 19, 20]
 else (bif Nat.ble i 5081 then .alpha [2] [2, 3, 6, 9, 19, 21]
 else .alpha [2] [2, 3, 6, 9, 19, 22]))
 else (bif Nat.ble i 5083 then .alpha [2] [2, 3, 6, 9, 20, 21]
 else (bif Nat.ble i 5084 then .alpha [2] [2, 3, 6, 9, 21, 22]
 else .alpha [2] [2, 3, 6, 10, 19, 21])))
 else (bif Nat.ble i 5088 then (bif Nat.ble i 5086 then .alpha [2] [2, 3, 6, 10, 20, 21]
 else (bif Nat.ble i 5087 then .alpha [2] [2, 3, 6, 10, 20, 22]
 else .alpha [2] [2, 3, 6, 10, 21, 22]))
 else (bif Nat.ble i 5089 then .alpha [2] [2, 3, 6, 19, 21, 22]
 else (bif Nat.ble i 5090 then .alpha [2] [2, 3, 7, 8, 19, 21]
 else .alpha [2] [2, 3, 7, 8, 20, 21]))))
 else (bif Nat.ble i 5097 then (bif Nat.ble i 5094 then (bif Nat.ble i 5092 then .alpha [2] [2, 3, 7, 8, 21, 22]
 else (bif Nat.ble i 5093 then .alpha [2] [2, 3, 7, 9, 19, 21]
 else .alpha [2] [2, 3, 7, 9, 19, 22]))
 else (bif Nat.ble i 5095 then .alpha [2] [2, 3, 7, 9, 20, 21]
 else (bif Nat.ble i 5096 then .alpha [2] [2, 3, 7, 9, 20, 22]
 else .alpha [2] [2, 3, 7, 9, 21, 22])))
 else (bif Nat.ble i 5100 then (bif Nat.ble i 5098 then .alpha [2] [2, 3, 7, 10, 19, 21]
 else (bif Nat.ble i 5099 then .alpha [2] [2, 3, 7, 10, 19, 22]
 else .alpha [2] [2, 3, 7, 10, 20, 21]))
 else (bif Nat.ble i 5101 then .alpha [2] [2, 3, 7, 10, 21, 22]
 else (bif Nat.ble i 5102 then .alpha [2] [2, 3, 7, 19, 20, 22]
 else .alpha [2] [2, 3, 7, 19, 21, 22]))))))

private def why1008 (i : Nat) : Reason :=
 (bif Nat.ble i 5127 then (bif Nat.ble i 5115 then (bif Nat.ble i 5109 then (bif Nat.ble i 5106 then (bif Nat.ble i 5104 then .alpha [2] [2, 3, 7, 20, 21, 22]
 else (bif Nat.ble i 5105 then .alpha [2] [2, 3, 8, 9, 19, 22]
 else .alpha [2] [2, 3, 8, 9, 20, 21]))
 else (bif Nat.ble i 5107 then .alpha [2] [2, 3, 8, 9, 20, 22]
 else (bif Nat.ble i 5108 then .alpha [2] [2, 3, 8, 9, 21, 22]
 else .alpha [2] [2, 3, 8, 10, 19, 21])))
 else (bif Nat.ble i 5112 then (bif Nat.ble i 5110 then .alpha [2] [2, 3, 8, 10, 19, 22]
 else (bif Nat.ble i 5111 then .alpha [2] [2, 3, 8, 10, 20, 21]
 else .alpha [2] [2, 3, 8, 10, 20, 22]))
 else (bif Nat.ble i 5113 then .alpha [2] [2, 3, 8, 10, 21, 22]
 else (bif Nat.ble i 5114 then .alpha [2] [2, 3, 8, 19, 20, 22]
 else .alpha [2] [2, 3, 8, 20, 21, 22]))))
 else (bif Nat.ble i 5121 then (bif Nat.ble i 5118 then (bif Nat.ble i 5116 then .alpha [2] [2, 3, 9, 10, 19, 22]
 else (bif Nat.ble i 5117 then .alpha [2] [2, 3, 9, 10, 20, 21]
 else .alpha [2] [2, 3, 9, 10, 21, 22]))
 else (bif Nat.ble i 5119 then .alpha [2] [2, 3, 9, 19, 20, 21]
 else (bif Nat.ble i 5120 then .alpha [2] [2, 3, 9, 19, 20, 22]
 else .alpha [2] [2, 3, 9, 19, 21, 22])))
 else (bif Nat.ble i 5124 then (bif Nat.ble i 5122 then .alpha [2] [2, 3, 9, 20, 21, 22]
 else (bif Nat.ble i 5123 then .alpha [2] [2, 3, 10, 19, 20, 21]
 else .alpha [2] [2, 3, 10, 19, 20, 22]))
 else (bif Nat.ble i 5125 then .alpha [2] [2, 3, 10, 19, 21, 22]
 else (bif Nat.ble i 5126 then .alpha [2] [2, 3, 19, 20, 21, 22]
 else .alpha [2] [2, 4, 5, 6, 19, 22])))))
 else (bif Nat.ble i 5139 then (bif Nat.ble i 5133 then (bif Nat.ble i 5130 then (bif Nat.ble i 5128 then .alpha [2] [2, 4, 5, 6, 20, 21]
 else (bif Nat.ble i 5129 then .alpha [2] [2, 4, 5, 6, 20, 22]
 else .alpha [2] [2, 4, 5, 6, 21, 22]))
 else (bif Nat.ble i 5131 then .alpha [2] [2, 4, 5, 7, 19, 22]
 else (bif Nat.ble i 5132 then .alpha [2] [2, 4, 5, 7, 20, 22]
 else .alpha [2] [2, 4, 5, 7, 21, 22])))
 else (bif Nat.ble i 5136 then (bif Nat.ble i 5134 then .alpha [2] [2, 4, 5, 8, 19, 22]
 else (bif Nat.ble i 5135 then .alpha [2] [2, 4, 5, 8, 20, 22]
 else .alpha [2] [2, 4, 5, 9, 21, 22]))
 else (bif Nat.ble i 5137 then .alpha [2] [2, 4, 5, 10, 19, 22]
 else (bif Nat.ble i 5138 then .alpha [2] [2, 4, 5, 10, 20, 21]
 else .alpha [2] [2, 4, 5, 10, 21, 22]))))
 else (bif Nat.ble i 5145 then (bif Nat.ble i 5142 then (bif Nat.ble i 5140 then .alpha [2] [2, 4, 5, 20, 21, 22]
 else (bif Nat.ble i 5141 then .alpha [2] [2, 4, 6, 7, 20, 21]
 else .alpha [2] [2, 4, 6, 7, 21, 22]))
 else (bif Nat.ble i 5143 then .alpha [2] [2, 4, 6, 8, 19, 21]
 else (bif Nat.ble i 5144 then .alpha [2] [2, 4, 6, 8, 19, 22]
 else .alpha [2] [2, 4, 6, 8, 20, 21])))
 else (bif Nat.ble i 5148 then (bif Nat.ble i 5146 then .alpha [2] [2, 4, 6, 8, 20, 22]
 else (bif Nat.ble i 5147 then .alpha [2] [2, 4, 6, 8, 21, 22]
 else .alpha [2] [2, 4, 6, 9, 19, 20]))
 else (bif Nat.ble i 5149 then .alpha [2] [2, 4, 6, 9, 19, 21]
 else (bif Nat.ble i 5150 then .alpha [2] [2, 4, 6, 9, 19, 22]
 else .alpha [2] [2, 4, 6, 9, 20, 21]))))))

private def why1056 (i : Nat) : Reason :=
 (bif Nat.ble i 5175 then (bif Nat.ble i 5163 then (bif Nat.ble i 5157 then (bif Nat.ble i 5154 then (bif Nat.ble i 5152 then .alpha [2] [2, 4, 6, 9, 20, 22]
 else (bif Nat.ble i 5153 then .alpha [2] [2, 4, 6, 9, 21, 22]
 else .alpha [2] [2, 4, 6, 10, 19, 22]))
 else (bif Nat.ble i 5155 then .alpha [2] [2, 4, 6, 10, 20, 21]
 else (bif Nat.ble i 5156 then .alpha [2] [2, 4, 6, 10, 20, 22]
 else .alpha [2] [2, 4, 6, 10, 21, 22])))
 else (bif Nat.ble i 5160 then (bif Nat.ble i 5158 then .alpha [2] [2, 4, 6, 19, 20, 21]
 else (bif Nat.ble i 5159 then .alpha [2] [2, 4, 6, 19, 20, 22]
 else .alpha [2] [2, 4, 6, 19, 21, 22]))
 else (bif Nat.ble i 5161 then .alpha [2] [2, 4, 6, 20, 21, 22]
 else (bif Nat.ble i 5162 then .alpha [2] [2, 4, 7, 8, 19, 22]
 else .alpha [2] [2, 4, 7, 8, 20, 21]))))
 else (bif Nat.ble i 5169 then (bif Nat.ble i 5166 then (bif Nat.ble i 5164 then .alpha [2] [2, 4, 7, 8, 20, 22]
 else (bif Nat.ble i 5165 then .alpha [2] [2, 4, 7, 8, 21, 22]
 else .alpha [2] [2, 4, 7, 10, 19, 22]))
 else (bif Nat.ble i 5167 then .alpha [2] [2, 4, 7, 10, 20, 22]
 else (bif Nat.ble i 5168 then .alpha [2] [2, 4, 7, 10, 21, 22]
 else .alpha [2] [2, 4, 8, 9, 19, 21])))
 else (bif Nat.ble i 5172 then (bif Nat.ble i 5170 then .alpha [2] [2, 4, 8, 9, 19, 22]
 else (bif Nat.ble i 5171 then .alpha [2] [2, 4, 8, 9, 20, 21]
 else .alpha [2] [2, 4, 8, 9, 20, 22]))
 else (bif Nat.ble i 5173 then .alpha [2] [2, 4, 8, 10, 19, 21]
 else (bif Nat.ble i 5174 then .alpha [2] [2, 4, 8, 10, 19, 22]
 else .alpha [2] [2, 4, 8, 10, 20, 21])))))
 else (bif Nat.ble i 5187 then (bif Nat.ble i 5181 then (bif Nat.ble i 5178 then (bif Nat.ble i 5176 then .alpha [2] [2, 4, 8, 10, 20, 22]
 else (bif Nat.ble i 5177 then .alpha [2] [2, 4, 8, 10, 21, 22]
 else .alpha [2] [2, 4, 8, 19, 21, 22]))
 else (bif Nat.ble i 5179 then .alpha [2] [2, 4, 8, 20, 21, 22]
 else (bif Nat.ble i 5180 then .alpha [2] [2, 4, 9, 10, 19, 22]
 else .alpha [2] [2, 4, 9, 10, 20, 22])))
 else (bif Nat.ble i 5184 then (bif Nat.ble i 5182 then .alpha [2] [2, 4, 9, 19, 20, 22]
 else (bif Nat.ble i 5183 then .alpha [2] [2, 4, 9, 19, 21, 22]
 else .alpha [2] [2, 4, 9, 20, 21, 22]))
 else (bif Nat.ble i 5185 then .alpha [2] [2, 4, 10, 19, 20, 21]
 else (bif Nat.ble i 5186 then .alpha [2] [2, 4, 10, 19, 20, 22]
 else .alpha [2] [2, 4, 10, 19, 21, 22]))))
 else (bif Nat.ble i 5193 then (bif Nat.ble i 5190 then (bif Nat.ble i 5188 then .alpha [2] [2, 4, 10, 20, 21, 22]
 else (bif Nat.ble i 5189 then .alpha [2] [2, 5, 6, 7, 19, 20]
 else .alpha [2] [2, 5, 6, 7, 20, 22]))
 else (bif Nat.ble i 5191 then .alpha [2] [2, 5, 6, 7, 21, 22]
 else (bif Nat.ble i 5192 then .alpha [2] [2, 5, 6, 8, 19, 21]
 else .alpha [2] [2, 5, 6, 8, 19, 22])))
 else (bif Nat.ble i 5196 then (bif Nat.ble i 5194 then .alpha [2] [2, 5, 6, 8, 20, 21]
 else (bif Nat.ble i 5195 then .alpha [2] [2, 5, 6, 8, 20, 22]
 else .alpha [2] [2, 5, 6, 8, 21, 22]))
 else (bif Nat.ble i 5197 then .alpha [2] [2, 5, 6, 9, 19, 22]
 else (bif Nat.ble i 5198 then .alpha [2] [2, 5, 6, 9, 20, 21]
 else .alpha [2] [2, 5, 6, 9, 21, 22]))))))

private def why1104 (i : Nat) : Reason :=
 (bif Nat.ble i 5223 then (bif Nat.ble i 5211 then (bif Nat.ble i 5205 then (bif Nat.ble i 5202 then (bif Nat.ble i 5200 then .alpha [2] [2, 5, 6, 10, 19, 22]
 else (bif Nat.ble i 5201 then .alpha [2] [2, 5, 6, 10, 20, 21]
 else .alpha [2] [2, 5, 6, 10, 20, 22]))
 else (bif Nat.ble i 5203 then .alpha [2] [2, 5, 6, 10, 21, 22]
 else (bif Nat.ble i 5204 then .alpha [2] [2, 5, 6, 19, 21, 22]
 else .alpha [2] [2, 5, 7, 8, 19, 22])))
 else (bif Nat.ble i 5208 then (bif Nat.ble i 5206 then .alpha [2] [2, 5, 7, 8, 20, 21]
 else (bif Nat.ble i 5207 then .alpha [2] [2, 5, 7, 8, 20, 22]
 else .alpha [2] [2, 5, 7, 8, 21, 22]))
 else (bif Nat.ble i 5209 then .alpha [2] [2, 5, 7, 10, 19, 22]
 else (bif Nat.ble i 5210 then .alpha [2] [2, 5, 7, 10, 20, 21]
 else .alpha [2] [2, 5, 7, 10, 20, 22]))))
 else (bif Nat.ble i 5217 then (bif Nat.ble i 5214 then (bif Nat.ble i 5212 then .alpha [2] [2, 5, 7, 10, 21, 22]
 else (bif Nat.ble i 5213 then .alpha [2] [2, 5, 7, 19, 20, 22]
 else .alpha [2] [2, 5, 7, 19, 21, 22]))
 else (bif Nat.ble i 5215 then .alpha [2] [2, 5, 7, 20, 21, 22]
 else (bif Nat.ble i 5216 then .alpha [2] [2, 5, 8, 9, 20, 21]
 else .alpha [2] [2, 5, 8, 10, 19, 22])))
 else (bif Nat.ble i 5220 then (bif Nat.ble i 5218 then .alpha [2] [2, 5, 8, 10, 20, 21]
 else (bif Nat.ble i 5219 then .alpha [2] [2, 5, 8, 10, 20, 22]
 else .alpha [2] [2, 5, 8, 19, 20, 21]))
 else (bif Nat.ble i 5221 then .alpha [2] [2, 5, 8, 19, 20, 22]
 else (bif Nat.ble i 5222 then .alpha [2] [2, 5, 8, 19, 21, 22]
 else .alpha [2] [2, 5, 8, 20, 21, 22])))))
 else (bif Nat.ble i 5235 then (bif Nat.ble i 5229 then (bif Nat.ble i 5226 then (bif Nat.ble i 5224 then .alpha [2] [2, 5, 9, 10, 20, 21]
 else (bif Nat.ble i 5225 then .alpha [2] [2, 5, 9, 10, 20, 22]
 else .alpha [2] [2, 5, 9, 19, 21, 22]))
 else (bif Nat.ble i 5227 then .alpha [2] [2, 5, 10, 19, 20, 21]
 else (bif Nat.ble i 5228 then .alpha [2] [2, 5, 10, 19, 21, 22]
 else .alpha [2] [2, 5, 10, 20, 21, 22])))
 else (bif Nat.ble i 5232 then (bif Nat.ble i 5230 then .alpha [2] [2, 6, 7, 8, 19, 21]
 else (bif Nat.ble i 5231 then .alpha [2] [2, 6, 7, 8, 19, 22]
 else .alpha [2] [2, 6, 7, 8, 20, 21]))
 else (bif Nat.ble i 5233 then .alpha [2] [2, 6, 7, 8, 20, 22]
 else (bif Nat.ble i 5234 then .alpha [2] [2, 6, 7, 8, 21, 22]
 else .alpha [2] [2, 6, 7, 9, 19, 21]))))
 else (bif Nat.ble i 5241 then (bif Nat.ble i 5238 then (bif Nat.ble i 5236 then .alpha [2] [2, 6, 7, 9, 19, 22]
 else (bif Nat.ble i 5237 then .alpha [2] [2, 6, 7, 9, 20, 21]
 else .alpha [2] [2, 6, 7, 9, 20, 22]))
 else (bif Nat.ble i 5239 then .alpha [2] [2, 6, 7, 9, 21, 22]
 else (bif Nat.ble i 5240 then .alpha [2] [2, 6, 7, 19, 21, 22]
 else .alpha [2] [2, 6, 7, 20, 21, 22])))
 else (bif Nat.ble i 5244 then (bif Nat.ble i 5242 then .alpha [2] [2, 6, 8, 9, 19, 21]
 else (bif Nat.ble i 5243 then .alpha [2] [2, 6, 8, 9, 19, 22]
 else .alpha [2] [2, 6, 8, 9, 20, 21]))
 else (bif Nat.ble i 5245 then .alpha [2] [2, 6, 8, 9, 20, 22]
 else (bif Nat.ble i 5246 then .alpha [2] [2, 6, 8, 9, 21, 22]
 else .alpha [2] [2, 6, 8, 10, 19, 20]))))))

private def why1152 (i : Nat) : Reason :=
 (bif Nat.ble i 5271 then (bif Nat.ble i 5259 then (bif Nat.ble i 5253 then (bif Nat.ble i 5250 then (bif Nat.ble i 5248 then .alpha [2] [2, 6, 8, 10, 19, 22]
 else (bif Nat.ble i 5249 then .alpha [2] [2, 6, 8, 10, 20, 21]
 else .alpha [2] [2, 6, 8, 10, 20, 22]))
 else (bif Nat.ble i 5251 then .alpha [2] [2, 6, 8, 10, 21, 22]
 else (bif Nat.ble i 5252 then .alpha [2] [2, 6, 8, 19, 20, 22]
 else .alpha [2] [2, 6, 8, 19, 21, 22])))
 else (bif Nat.ble i 5256 then (bif Nat.ble i 5254 then .alpha [2] [2, 6, 8, 20, 21, 22]
 else (bif Nat.ble i 5255 then .alpha [2] [2, 6, 9, 10, 19, 21]
 else .alpha [2] [2, 6, 9, 10, 19, 22]))
 else (bif Nat.ble i 5257 then .alpha [2] [2, 6, 9, 10, 20, 21]
 else (bif Nat.ble i 5258 then .alpha [2] [2, 6, 9, 10, 20, 22]
 else .alpha [2] [2, 6, 9, 10, 21, 22]))))
 else (bif Nat.ble i 5265 then (bif Nat.ble i 5262 then (bif Nat.ble i 5260 then .alpha [2] [2, 6, 9, 19, 20, 22]
 else (bif Nat.ble i 5261 then .alpha [2] [2, 6, 9, 19, 21, 22]
 else .alpha [2] [2, 6, 9, 20, 21, 22]))
 else (bif Nat.ble i 5263 then .alpha [2] [2, 6, 10, 19, 21, 22]
 else (bif Nat.ble i 5264 then .alpha [2] [2, 6, 10, 20, 21, 22]
 else .alpha [2] [2, 7, 8, 10, 20, 22])))
 else (bif Nat.ble i 5268 then (bif Nat.ble i 5266 then .alpha [2] [2, 7, 8, 19, 20, 22]
 else (bif Nat.ble i 5267 then .alpha [2] [2, 7, 8, 19, 21, 22]
 else .alpha [2] [2, 7, 8, 20, 21, 22]))
 else (bif Nat.ble i 5269 then .alpha [2] [2, 7, 9, 19, 20, 22]
 else (bif Nat.ble i 5270 then .alpha [2] [2, 7, 9, 19, 21, 22]
 else .alpha [2] [2, 7, 9, 20, 21, 22])))))
 else (bif Nat.ble i 5283 then (bif Nat.ble i 5277 then (bif Nat.ble i 5274 then (bif Nat.ble i 5272 then .alpha [2] [2, 7, 10, 19, 21, 22]
 else (bif Nat.ble i 5273 then .alpha [2] [2, 7, 10, 20, 21, 22]
 else .alpha [2] [2, 7, 19, 20, 21, 22]))
 else (bif Nat.ble i 5275 then .alpha [2] [2, 8, 9, 19, 21, 22]
 else (bif Nat.ble i 5276 then .alpha [2] [2, 8, 9, 20, 21, 22]
 else .alpha [2] [2, 8, 10, 19, 20, 22])))
 else (bif Nat.ble i 5280 then (bif Nat.ble i 5278 then .alpha [2] [2, 8, 10, 19, 21, 22]
 else (bif Nat.ble i 5279 then .alpha [2] [2, 8, 10, 20, 21, 22]
 else .alpha [2] [2, 9, 10, 19, 20, 21]))
 else (bif Nat.ble i 5281 then .alpha [2] [2, 9, 10, 19, 20, 22]
 else (bif Nat.ble i 5282 then .alpha [2] [2, 9, 10, 19, 21, 22]
 else .alpha [2] [2, 9, 10, 20, 21, 22]))))
 else (bif Nat.ble i 5289 then (bif Nat.ble i 5286 then (bif Nat.ble i 5284 then .alpha [2] [2, 9, 19, 20, 21, 22]
 else (bif Nat.ble i 5285 then .alpha [2] [2, 10, 19, 20, 21, 22]
 else .alpha [2] [3, 4, 5, 6, 21, 22]))
 else (bif Nat.ble i 5287 then .alpha [2] [3, 4, 5, 8, 20, 22]
 else (bif Nat.ble i 5288 then .alpha [2] [3, 4, 5, 10, 20, 21]
 else .alpha [2] [3, 4, 5, 10, 20, 22])))
 else (bif Nat.ble i 5292 then (bif Nat.ble i 5290 then .alpha [2] [3, 4, 5, 10, 21, 22]
 else (bif Nat.ble i 5291 then .alpha [2] [3, 4, 6, 7, 19, 22]
 else .alpha [2] [3, 4, 6, 7, 20, 22]))
 else (bif Nat.ble i 5293 then .alpha [2] [3, 4, 6, 7, 21, 22]
 else (bif Nat.ble i 5294 then .alpha [2] [3, 4, 6, 8, 19, 22]
 else .alpha [2] [3, 4, 6, 8, 20, 21]))))))

private def why1200 (i : Nat) : Reason :=
 (bif Nat.ble i 5319 then (bif Nat.ble i 5307 then (bif Nat.ble i 5301 then (bif Nat.ble i 5298 then (bif Nat.ble i 5296 then .alpha [2] [3, 4, 6, 8, 20, 22]
 else (bif Nat.ble i 5297 then .alpha [2] [3, 4, 6, 9, 20, 22]
 else .alpha [2] [3, 4, 6, 9, 21, 22]))
 else (bif Nat.ble i 5299 then .alpha [2] [3, 4, 6, 10, 20, 21]
 else (bif Nat.ble i 5300 then .alpha [2] [3, 4, 6, 10, 20, 22]
 else .alpha [2] [3, 4, 6, 10, 21, 22])))
 else (bif Nat.ble i 5304 then (bif Nat.ble i 5302 then .alpha [2] [3, 4, 7, 10, 19, 21]
 else (bif Nat.ble i 5303 then .alpha [2] [3, 4, 7, 10, 19, 22]
 else .alpha [2] [3, 4, 7, 10, 20, 22]))
 else (bif Nat.ble i 5305 then .alpha [2] [3, 4, 8, 19, 20, 21]
 else (bif Nat.ble i 5306 then .alpha [2] [3, 4, 9, 19, 21, 22]
 else .alpha [2] [3, 4, 9, 20, 21, 22]))))
 else (bif Nat.ble i 5313 then (bif Nat.ble i 5310 then (bif Nat.ble i 5308 then .alpha [2] [3, 4, 10, 19, 20, 21]
 else (bif Nat.ble i 5309 then .alpha [2] [3, 5, 6, 7, 20, 22]
 else .alpha [2] [3, 5, 6, 7, 21, 22]))
 else (bif Nat.ble i 5311 then .alpha [2] [3, 5, 6, 8, 20, 21]
 else (bif Nat.ble i 5312 then .alpha [2] [3, 5, 6, 8, 20, 22]
 else .alpha [2] [3, 5, 6, 9, 19, 21])))
 else (bif Nat.ble i 5316 then (bif Nat.ble i 5314 then .alpha [2] [3, 5, 6, 9, 19, 22]
 else (bif Nat.ble i 5315 then .alpha [2] [3, 5, 6, 9, 20, 21]
 else .alpha [2] [3, 5, 6, 9, 21, 22]))
 else (bif Nat.ble i 5317 then .alpha [2] [3, 5, 6, 10, 20, 21]
 else (bif Nat.ble i 5318 then .alpha [2] [3, 5, 6, 10, 20, 22]
 else .alpha [2] [3, 5, 6, 10, 21, 22])))))
 else (bif Nat.ble i 5331 then (bif Nat.ble i 5325 then (bif Nat.ble i 5322 then (bif Nat.ble i 5320 then .alpha [2] [3, 5, 6, 19, 20, 21]
 else (bif Nat.ble i 5321 then .alpha [2] [3, 5, 7, 8, 19, 21]
 else .alpha [2] [3, 5, 7, 8, 19, 22]))
 else (bif Nat.ble i 5323 then .alpha [2] [3, 5, 7, 8, 20, 21]
 else (bif Nat.ble i 5324 then .alpha [2] [3, 5, 7, 8, 20, 22]
 else .alpha [2] [3, 5, 7, 8, 21, 22])))
 else (bif Nat.ble i 5328 then (bif Nat.ble i 5326 then .alpha [2] [3, 5, 7, 9, 19, 20]
 else (bif Nat.ble i 5327 then .alpha [2] [3, 5, 7, 9, 19, 21]
 else .alpha [2] [3, 5, 7, 9, 19, 22]))
 else (bif Nat.ble i 5329 then .alpha [2] [3, 5, 7, 9, 20, 21]
 else (bif Nat.ble i 5330 then .alpha [2] [3, 5, 7, 9, 20, 22]
 else .alpha [2] [3, 5, 7, 9, 21, 22]))))
 else (bif Nat.ble i 5337 then (bif Nat.ble i 5334 then (bif Nat.ble i 5332 then .alpha [2] [3, 5, 7, 10, 19, 22]
 else (bif Nat.ble i 5333 then .alpha [2] [3, 5, 7, 10, 20, 22]
 else .alpha [2] [3, 5, 7, 10, 21, 22]))
 else (bif Nat.ble i 5335 then .alpha [2] [3, 5, 7, 19, 21, 22]
 else (bif Nat.ble i 5336 then .alpha [2] [3, 5, 8, 9, 19, 22]
 else .alpha [2] [3, 5, 8, 9, 20, 22])))
 else (bif Nat.ble i 5340 then (bif Nat.ble i 5338 then .alpha [2] [3, 5, 8, 9, 21, 22]
 else (bif Nat.ble i 5339 then .alpha [2] [3, 5, 8, 10, 19, 22]
 else .alpha [2] [3, 5, 8, 10, 20, 21]))
 else (bif Nat.ble i 5341 then .alpha [2] [3, 5, 8, 10, 21, 22]
 else (bif Nat.ble i 5342 then .alpha [2] [3, 5, 8, 19, 20, 22]
 else .alpha [2] [3, 5, 9, 10, 20, 21]))))))

private def why1248 (i : Nat) : Reason :=
 (bif Nat.ble i 5367 then (bif Nat.ble i 5355 then (bif Nat.ble i 5349 then (bif Nat.ble i 5346 then (bif Nat.ble i 5344 then .alpha [2] [3, 5, 9, 10, 20, 22]
 else (bif Nat.ble i 5345 then .alpha [2] [3, 5, 9, 10, 21, 22]
 else .alpha [2] [3, 5, 9, 19, 21, 22]))
 else (bif Nat.ble i 5347 then .alpha [2] [3, 5, 9, 20, 21, 22]
 else (bif Nat.ble i 5348 then .alpha [2] [3, 5, 10, 19, 21, 22]
 else .alpha [2] [3, 5, 10, 20, 21, 22])))
 else (bif Nat.ble i 5352 then (bif Nat.ble i 5350 then .alpha [2] [3, 6, 7, 8, 19, 22]
 else (bif Nat.ble i 5351 then .alpha [2] [3, 6, 7, 8, 20, 21]
 else .alpha [2] [3, 6, 7, 8, 20, 22]))
 else (bif Nat.ble i 5353 then .alpha [2] [3, 6, 7, 8, 21, 22]
 else (bif Nat.ble i 5354 then .alpha [2] [3, 6, 7, 9, 19, 22]
 else .alpha [2] [3, 6, 7, 9, 20, 21]))))
 else (bif Nat.ble i 5361 then (bif Nat.ble i 5358 then (bif Nat.ble i 5356 then .alpha [2] [3, 6, 7, 9, 20, 22]
 else (bif Nat.ble i 5357 then .alpha [2] [3, 6, 7, 9, 21, 22]
 else .alpha [2] [3, 6, 7, 10, 19, 22]))
 else (bif Nat.ble i 5359 then .alpha [2] [3, 6, 7, 10, 20, 22]
 else (bif Nat.ble i 5360 then .alpha [2] [3, 6, 7, 10, 21, 22]
 else .alpha [2] [3, 6, 7, 19, 21, 22])))
 else (bif Nat.ble i 5364 then (bif Nat.ble i 5362 then .alpha [2] [3, 6, 7, 20, 21, 22]
 else (bif Nat.ble i 5363 then .alpha [2] [3, 6, 8, 9, 19, 21]
 else .alpha [2] [3, 6, 8, 9, 19, 22]))
 else (bif Nat.ble i 5365 then .alpha [2] [3, 6, 8, 9, 20, 21]
 else (bif Nat.ble i 5366 then .alpha [2] [3, 6, 8, 9, 20, 22]
 else .alpha [2] [3, 6, 8, 9, 21, 22])))))
 else (bif Nat.ble i 5379 then (bif Nat.ble i 5373 then (bif Nat.ble i 5370 then (bif Nat.ble i 5368 then .alpha [2] [3, 6, 8, 10, 19, 22]
 else (bif Nat.ble i 5369 then .alpha [2] [3, 6, 8, 10, 20, 21]
 else .alpha [2] [3, 6, 8, 10, 20, 22]))
 else (bif Nat.ble i 5371 then .alpha [2] [3, 6, 8, 10, 21, 22]
 else (bif Nat.ble i 5372 then .alpha [2] [3, 6, 8, 19, 21, 22]
 else .alpha [2] [3, 6, 8, 20, 21, 22])))
 else (bif Nat.ble i 5376 then (bif Nat.ble i 5374 then .alpha [2] [3, 6, 9, 10, 20, 21]
 else (bif Nat.ble i 5375 then .alpha [2] [3, 6, 9, 10, 20, 22]
 else .alpha [2] [3, 6, 9, 10, 21, 22]))
 else (bif Nat.ble i 5377 then .alpha [2] [3, 6, 9, 19, 21, 22]
 else (bif Nat.ble i 5378 then .alpha [2] [3, 6, 9, 20, 21, 22]
 else .alpha [2] [3, 6, 10, 19, 21, 22]))))
 else (bif Nat.ble i 5385 then (bif Nat.ble i 5382 then (bif Nat.ble i 5380 then .alpha [2] [3, 6, 10, 20, 21, 22]
 else (bif Nat.ble i 5381 then .alpha [2] [3, 7, 8, 9, 19, 22]
 else .alpha [2] [3, 7, 8, 9, 20, 22]))
 else (bif Nat.ble i 5383 then .alpha [2] [3, 7, 8, 9, 21, 22]
 else (bif Nat.ble i 5384 then .alpha [2] [3, 7, 8, 19, 21, 22]
 else .alpha [2] [3, 7, 8, 20, 21, 22])))
 else (bif Nat.ble i 5388 then (bif Nat.ble i 5386 then .alpha [2] [3, 7, 9, 10, 19, 22]
 else (bif Nat.ble i 5387 then .alpha [2] [3, 7, 9, 10, 20, 21]
 else .alpha [2] [3, 7, 9, 10, 20, 22]))
 else (bif Nat.ble i 5389 then .alpha [2] [3, 7, 9, 10, 21, 22]
 else (bif Nat.ble i 5390 then .alpha [2] [3, 7, 9, 19, 21, 22]
 else .alpha [2] [3, 7, 9, 20, 21, 22]))))))

private def why1296 (i : Nat) : Reason :=
 (bif Nat.ble i 5415 then (bif Nat.ble i 5403 then (bif Nat.ble i 5397 then (bif Nat.ble i 5394 then (bif Nat.ble i 5392 then .alpha [2] [3, 7, 10, 20, 21, 22]
 else (bif Nat.ble i 5393 then .alpha [2] [3, 8, 9, 10, 19, 21]
 else .alpha [2] [3, 8, 9, 10, 19, 22]))
 else (bif Nat.ble i 5395 then .alpha [2] [3, 8, 9, 10, 20, 22]
 else (bif Nat.ble i 5396 then .alpha [2] [3, 8, 9, 19, 20, 21]
 else .alpha [2] [3, 8, 9, 19, 21, 22])))
 else (bif Nat.ble i 5400 then (bif Nat.ble i 5398 then .alpha [2] [3, 8, 9, 20, 21, 22]
 else (bif Nat.ble i 5399 then .alpha [2] [3, 8, 10, 19, 20, 22]
 else .alpha [2] [3, 8, 10, 19, 21, 22]))
 else (bif Nat.ble i 5401 then .alpha [2] [3, 8, 10, 20, 21, 22]
 else (bif Nat.ble i 5402 then .alpha [2] [3, 9, 10, 19, 21, 22]
 else .alpha [2] [3, 9, 10, 20, 21, 22]))))
 else (bif Nat.ble i 5409 then (bif Nat.ble i 5406 then (bif Nat.ble i 5404 then .alpha [2] [3, 9, 19, 20, 21, 22]
 else (bif Nat.ble i 5405 then .alpha [2] [3, 10, 19, 20, 21, 22]
 else .alpha [2] [4, 5, 6, 7, 20, 21]))
 else (bif Nat.ble i 5407 then .alpha [2] [4, 5, 6, 7, 20, 22]
 else (bif Nat.ble i 5408 then .alpha [2] [4, 5, 6, 7, 21, 22]
 else .alpha [2] [4, 5, 6, 8, 20, 21])))
 else (bif Nat.ble i 5412 then (bif Nat.ble i 5410 then .alpha [2] [4, 5, 6, 8, 20, 22]
 else (bif Nat.ble i 5411 then .alpha [2] [4, 5, 6, 9, 21, 22]
 else .alpha [2] [4, 5, 6, 10, 19, 20]))
 else (bif Nat.ble i 5413 then .alpha [2] [4, 5, 6, 10, 20, 21]
 else (bif Nat.ble i 5414 then .alpha [2] [4, 5, 6, 10, 20, 22]
 else .alpha [2] [4, 5, 6, 10, 21, 22])))))
 else (bif Nat.ble i 5427 then (bif Nat.ble i 5421 then (bif Nat.ble i 5418 then (bif Nat.ble i 5416 then .alpha [2] [4, 5, 6, 19, 20, 21]
 else (bif Nat.ble i 5417 then .alpha [2] [4, 5, 7, 8, 20, 21]
 else .alpha [2] [4, 5, 7, 8, 20, 22]))
 else (bif Nat.ble i 5419 then .alpha [2] [4, 5, 7, 8, 21, 22]
 else (bif Nat.ble i 5420 then .alpha [2] [4, 5, 7, 9, 20, 21]
 else .alpha [2] [4, 5, 7, 9, 20, 22])))
 else (bif Nat.ble i 5424 then (bif Nat.ble i 5422 then .alpha [2] [4, 5, 7, 9, 21, 22]
 else (bif Nat.ble i 5423 then .alpha [2] [4, 5, 7, 10, 19, 22]
 else .alpha [2] [4, 5, 7, 10, 20, 21]))
 else (bif Nat.ble i 5425 then .alpha [2] [4, 5, 7, 10, 20, 22]
 else (bif Nat.ble i 5426 then .alpha [2] [4, 5, 7, 10, 21, 22]
 else .alpha [2] [4, 5, 8, 9, 20, 21]))))
 else (bif Nat.ble i 5433 then (bif Nat.ble i 5430 then (bif Nat.ble i 5428 then .alpha [2] [4, 5, 8, 9, 20, 22]
 else (bif Nat.ble i 5429 then .alpha [2] [4, 5, 8, 10, 19, 20]
 else .alpha [2] [4, 5, 8, 10, 19, 22]))
 else (bif Nat.ble i 5431 then .alpha [2] [4, 5, 8, 10, 20, 22]
 else (bif Nat.ble i 5432 then .alpha [2] [4, 5, 8, 20, 21, 22]
 else .alpha [2] [4, 5, 9, 10, 20, 21])))
 else (bif Nat.ble i 5436 then (bif Nat.ble i 5434 then .alpha [2] [4, 5, 9, 10, 20, 22]
 else (bif Nat.ble i 5435 then .alpha [2] [4, 5, 9, 10, 21, 22]
 else .alpha [2] [4, 5, 9, 19, 21, 22]))
 else (bif Nat.ble i 5437 then .alpha [2] [4, 5, 9, 20, 21, 22]
 else (bif Nat.ble i 5438 then .alpha [2] [4, 5, 10, 20, 21, 22]
 else .alpha [2] [4, 6, 7, 8, 19, 21]))))))

private def why1344 (i : Nat) : Reason :=
 (bif Nat.ble i 5463 then (bif Nat.ble i 5451 then (bif Nat.ble i 5445 then (bif Nat.ble i 5442 then (bif Nat.ble i 5440 then .alpha [2] [4, 6, 7, 8, 20, 21]
 else (bif Nat.ble i 5441 then .alpha [2] [4, 6, 7, 8, 20, 22]
 else .alpha [2] [4, 6, 7, 8, 21, 22]))
 else (bif Nat.ble i 5443 then .alpha [2] [4, 6, 7, 9, 19, 22]
 else (bif Nat.ble i 5444 then .alpha [2] [4, 6, 7, 9, 20, 22]
 else .alpha [2] [4, 6, 7, 9, 21, 22])))
 else (bif Nat.ble i 5448 then (bif Nat.ble i 5446 then .alpha [2] [4, 6, 7, 10, 19, 21]
 else (bif Nat.ble i 5447 then .alpha [2] [4, 6, 7, 10, 20, 22]
 else .alpha [2] [4, 6, 7, 10, 21, 22]))
 else (bif Nat.ble i 5449 then .alpha [2] [4, 6, 7, 20, 21, 22]
 else (bif Nat.ble i 5450 then .alpha [2] [4, 6, 8, 9, 20, 21]
 else .alpha [2] [4, 6, 8, 9, 20, 22]))))
 else (bif Nat.ble i 5457 then (bif Nat.ble i 5454 then (bif Nat.ble i 5452 then .alpha [2] [4, 6, 8, 10, 19, 21]
 else (bif Nat.ble i 5453 then .alpha [2] [4, 6, 8, 10, 19, 22]
 else .alpha [2] [4, 6, 8, 10, 20, 21]))
 else (bif Nat.ble i 5455 then .alpha [2] [4, 6, 8, 10, 20, 22]
 else (bif Nat.ble i 5456 then .alpha [2] [4, 6, 8, 10, 21, 22]
 else .alpha [2] [4, 6, 8, 19, 20, 22])))
 else (bif Nat.ble i 5460 then (bif Nat.ble i 5458 then .alpha [2] [4, 6, 8, 20, 21, 22]
 else (bif Nat.ble i 5459 then .alpha [2] [4, 6, 9, 10, 20, 21]
 else .alpha [2] [4, 6, 9, 10, 21, 22]))
 else (bif Nat.ble i 5461 then .alpha [2] [4, 6, 9, 19, 20, 22]
 else (bif Nat.ble i 5462 then .alpha [2] [4, 6, 9, 19, 21, 22]
 else .alpha [2] [4, 6, 9, 20, 21, 22])))))
 else (bif Nat.ble i 5475 then (bif Nat.ble i 5469 then (bif Nat.ble i 5466 then (bif Nat.ble i 5464 then .alpha [2] [4, 6, 10, 20, 21, 22]
 else (bif Nat.ble i 5465 then .alpha [2] [4, 7, 8, 9, 19, 22]
 else .alpha [2] [4, 7, 8, 9, 20, 21]))
 else (bif Nat.ble i 5467 then .alpha [2] [4, 7, 8, 9, 20, 22]
 else (bif Nat.ble i 5468 then .alpha [2] [4, 7, 8, 9, 21, 22]
 else .alpha [2] [4, 7, 8, 10, 19, 22])))
 else (bif Nat.ble i 5472 then (bif Nat.ble i 5470 then .alpha [2] [4, 7, 8, 10, 20, 21]
 else (bif Nat.ble i 5471 then .alpha [2] [4, 7, 8, 10, 20, 22]
 else .alpha [2] [4, 7, 8, 10, 21, 22]))
 else (bif Nat.ble i 5473 then .alpha [2] [4, 7, 8, 19, 21, 22]
 else (bif Nat.ble i 5474 then .alpha [2] [4, 7, 8, 20, 21, 22]
 else .alpha [2] [4, 7, 9, 10, 19, 21]))))
 else (bif Nat.ble i 5481 then (bif Nat.ble i 5478 then (bif Nat.ble i 5476 then .alpha [2] [4, 7, 9, 10, 20, 21]
 else (bif Nat.ble i 5477 then .alpha [2] [4, 7, 9, 10, 20, 22]
 else .alpha [2] [4, 7, 9, 10, 21, 22]))
 else (bif Nat.ble i 5479 then .alpha [2] [4, 7, 9, 19, 21, 22]
 else (bif Nat.ble i 5480 then .alpha [2] [4, 7, 9, 20, 21, 22]
 else .alpha [2] [4, 7, 10, 20, 21, 22])))
 else (bif Nat.ble i 5484 then (bif Nat.ble i 5482 then .alpha [2] [4, 8, 9, 10, 20, 21]
 else (bif Nat.ble i 5483 then .alpha [2] [4, 8, 9, 10, 20, 22]
 else .alpha [2] [4, 8, 9, 10, 21, 22]))
 else (bif Nat.ble i 5485 then .alpha [2] [4, 8, 9, 19, 21, 22]
 else (bif Nat.ble i 5486 then .alpha [2] [4, 8, 9, 20, 21, 22]
 else .alpha [2] [4, 8, 10, 19, 20, 22]))))))

private def why1392 (i : Nat) : Reason :=
 (bif Nat.ble i 5511 then (bif Nat.ble i 5499 then (bif Nat.ble i 5493 then (bif Nat.ble i 5490 then (bif Nat.ble i 5488 then .alpha [2] [4, 8, 10, 19, 21, 22]
 else (bif Nat.ble i 5489 then .alpha [2] [4, 8, 10, 20, 21, 22]
 else .alpha [2] [4, 9, 10, 19, 20, 22]))
 else (bif Nat.ble i 5491 then .alpha [2] [4, 9, 10, 19, 21, 22]
 else (bif Nat.ble i 5492 then .alpha [2] [4, 9, 10, 20, 21, 22]
 else .alpha [2] [4, 10, 19, 20, 21, 22])))
 else (bif Nat.ble i 5496 then (bif Nat.ble i 5494 then .alpha [2] [5, 6, 7, 8, 20, 21]
 else (bif Nat.ble i 5495 then .alpha [2] [5, 6, 7, 8, 20, 22]
 else .alpha [2] [5, 6, 7, 8, 21, 22]))
 else (bif Nat.ble i 5497 then .alpha [2] [5, 6, 7, 9, 20, 21]
 else (bif Nat.ble i 5498 then .alpha [2] [5, 6, 7, 9, 20, 22]
 else .alpha [2] [5, 6, 7, 9, 21, 22]))))
 else (bif Nat.ble i 5505 then (bif Nat.ble i 5502 then (bif Nat.ble i 5500 then .alpha [2] [5, 6, 7, 10, 19, 22]
 else (bif Nat.ble i 5501 then .alpha [2] [5, 6, 7, 10, 20, 21]
 else .alpha [2] [5, 6, 7, 10, 20, 22]))
 else (bif Nat.ble i 5503 then .alpha [2] [5, 6, 7, 10, 21, 22]
 else (bif Nat.ble i 5504 then .alpha [2] [5, 6, 7, 19, 21, 22]
 else .alpha [2] [5, 6, 7, 20, 21, 22])))
 else (bif Nat.ble i 5508 then (bif Nat.ble i 5506 then .alpha [2] [5, 6, 8, 9, 19, 22]
 else (bif Nat.ble i 5507 then .alpha [2] [5, 6, 8, 9, 20, 22]
 else .alpha [2] [5, 6, 8, 9, 21, 22]))
 else (bif Nat.ble i 5509 then .alpha [2] [5, 6, 8, 10, 19, 22]
 else (bif Nat.ble i 5510 then .alpha [2] [5, 6, 8, 10, 20, 21]
 else .alpha [2] [5, 6, 8, 10, 20, 22])))))
 else (bif Nat.ble i 5523 then (bif Nat.ble i 5517 then (bif Nat.ble i 5514 then (bif Nat.ble i 5512 then .alpha [2] [5, 6, 8, 10, 21, 22]
 else (bif Nat.ble i 5513 then .alpha [2] [5, 6, 8, 19, 20, 22]
 else .alpha [2] [5, 6, 8, 19, 21, 22]))
 else (bif Nat.ble i 5515 then .alpha [2] [5, 6, 8, 20, 21, 22]
 else (bif Nat.ble i 5516 then .alpha [2] [5, 6, 9, 10, 20, 22]
 else .alpha [2] [5, 6, 9, 10, 21, 22])))
 else (bif Nat.ble i 5520 then (bif Nat.ble i 5518 then .alpha [2] [5, 6, 9, 19, 21, 22]
 else (bif Nat.ble i 5519 then .alpha [2] [5, 6, 9, 20, 21, 22]
 else .alpha [2] [5, 6, 10, 19, 20, 21]))
 else (bif Nat.ble i 5521 then .alpha [2] [5, 6, 10, 19, 20, 22]
 else (bif Nat.ble i 5522 then .alpha [2] [5, 6, 10, 19, 21, 22]
 else .alpha [2] [5, 6, 10, 20, 21, 22]))))
 else (bif Nat.ble i 5529 then (bif Nat.ble i 5526 then (bif Nat.ble i 5524 then .alpha [2] [5, 7, 8, 9, 20, 22]
 else (bif Nat.ble i 5525 then .alpha [2] [5, 7, 8, 9, 21, 22]
 else .alpha [2] [5, 7, 8, 10, 19, 20]))
 else (bif Nat.ble i 5527 then .alpha [2] [5, 7, 8, 10, 20, 21]
 else (bif Nat.ble i 5528 then .alpha [2] [5, 7, 8, 10, 20, 22]
 else .alpha [2] [5, 7, 8, 10, 21, 22])))
 else (bif Nat.ble i 5532 then (bif Nat.ble i 5530 then .alpha [2] [5, 7, 8, 19, 20, 22]
 else (bif Nat.ble i 5531 then .alpha [2] [5, 7, 8, 19, 21, 22]
 else .alpha [2] [5, 7, 8, 20, 21, 22]))
 else (bif Nat.ble i 5533 then .alpha [2] [5, 7, 9, 10, 19, 22]
 else (bif Nat.ble i 5534 then .alpha [2] [5, 7, 9, 10, 20, 21]
 else .alpha [2] [5, 7, 9, 10, 20, 22]))))))

private def why1440 (i : Nat) : Reason :=
 (bif Nat.ble i 5559 then (bif Nat.ble i 5547 then (bif Nat.ble i 5541 then (bif Nat.ble i 5538 then (bif Nat.ble i 5536 then .alpha [2] [5, 7, 9, 10, 21, 22]
 else (bif Nat.ble i 5537 then .alpha [2] [5, 7, 9, 19, 20, 21]
 else .alpha [2] [5, 7, 9, 19, 20, 22]))
 else (bif Nat.ble i 5539 then .alpha [2] [5, 7, 9, 19, 21, 22]
 else (bif Nat.ble i 5540 then .alpha [2] [5, 7, 9, 20, 21, 22]
 else .alpha [2] [5, 7, 10, 19, 20, 22])))
 else (bif Nat.ble i 5544 then (bif Nat.ble i 5542 then .alpha [2] [5, 7, 10, 19, 21, 22]
 else (bif Nat.ble i 5543 then .alpha [2] [5, 7, 10, 20, 21, 22]
 else .alpha [2] [5, 8, 9, 10, 19, 21]))
 else (bif Nat.ble i 5545 then .alpha [2] [5, 8, 9, 10, 19, 22]
 else (bif Nat.ble i 5546 then .alpha [2] [5, 8, 9, 10, 20, 22]
 else .alpha [2] [5, 8, 9, 10, 21, 22]))))
 else (bif Nat.ble i 5553 then (bif Nat.ble i 5550 then (bif Nat.ble i 5548 then .alpha [2] [5, 8, 9, 19, 20, 22]
 else (bif Nat.ble i 5549 then .alpha [2] [5, 8, 10, 19, 20, 22]
 else .alpha [2] [5, 8, 10, 19, 21, 22]))
 else (bif Nat.ble i 5551 then .alpha [2] [5, 8, 10, 20, 21, 22]
 else (bif Nat.ble i 5552 then .alpha [2] [5, 9, 10, 19, 20, 22]
 else .alpha [2] [5, 9, 10, 19, 21, 22])))
 else (bif Nat.ble i 5556 then (bif Nat.ble i 5554 then .alpha [2] [5, 9, 10, 20, 21, 22]
 else (bif Nat.ble i 5555 then .alpha [2] [5, 9, 19, 20, 21, 22]
 else .alpha [2] [6, 7, 8, 9, 19, 21]))
 else (bif Nat.ble i 5557 then .alpha [2] [6, 7, 8, 9, 20, 21]
 else (bif Nat.ble i 5558 then .alpha [2] [6, 7, 8, 9, 20, 22]
 else .alpha [2] [6, 7, 8, 9, 21, 22])))))
 else (bif Nat.ble i 5571 then (bif Nat.ble i 5565 then (bif Nat.ble i 5562 then (bif Nat.ble i 5560 then .alpha [2] [6, 7, 8, 10, 20, 21]
 else (bif Nat.ble i 5561 then .alpha [2] [6, 7, 8, 10, 21, 22]
 else .alpha [2] [6, 7, 8, 19, 21, 22]))
 else (bif Nat.ble i 5563 then .alpha [2] [6, 7, 8, 20, 21, 22]
 else (bif Nat.ble i 5564 then .alpha [2] [6, 7, 9, 10, 19, 22]
 else .alpha [2] [6, 7, 9, 10, 20, 21])))
 else (bif Nat.ble i 5568 then (bif Nat.ble i 5566 then .alpha [2] [6, 7, 9, 10, 20, 22]
 else (bif Nat.ble i 5567 then .alpha [2] [6, 7, 9, 10, 21, 22]
 else .alpha [2] [6, 7, 9, 19, 20, 22]))
 else (bif Nat.ble i 5569 then .alpha [2] [6, 7, 9, 19, 21, 22]
 else (bif Nat.ble i 5570 then .alpha [2] [6, 7, 9, 20, 21, 22]
 else .alpha [2] [6, 7, 10, 19, 20, 22]))))
 else (bif Nat.ble i 5577 then (bif Nat.ble i 5574 then (bif Nat.ble i 5572 then .alpha [2] [6, 7, 10, 19, 21, 22]
 else (bif Nat.ble i 5573 then .alpha [2] [6, 7, 10, 20, 21, 22]
 else .alpha [2] [6, 7, 19, 20, 21, 22]))
 else (bif Nat.ble i 5575 then .alpha [2] [6, 8, 9, 10, 19, 22]
 else (bif Nat.ble i 5576 then .alpha [2] [6, 8, 9, 10, 20, 21]
 else .alpha [2] [6, 8, 9, 10, 20, 22])))
 else (bif Nat.ble i 5580 then (bif Nat.ble i 5578 then .alpha [2] [6, 8, 9, 10, 21, 22]
 else (bif Nat.ble i 5579 then .alpha [2] [6, 8, 9, 19, 20, 22]
 else .alpha [2] [6, 8, 9, 20, 21, 22]))
 else (bif Nat.ble i 5581 then .alpha [2] [6, 8, 10, 19, 20, 21]
 else (bif Nat.ble i 5582 then .alpha [2] [6, 8, 10, 19, 20, 22]
 else .alpha [2] [6, 8, 10, 19, 21, 22]))))))

private def why1488 (i : Nat) : Reason :=
 (bif Nat.ble i 5607 then (bif Nat.ble i 5595 then (bif Nat.ble i 5589 then (bif Nat.ble i 5586 then (bif Nat.ble i 5584 then .alpha [2] [6, 8, 10, 20, 21, 22]
 else (bif Nat.ble i 5585 then .alpha [2] [6, 9, 10, 19, 21, 22]
 else .alpha [2] [6, 9, 10, 20, 21, 22]))
 else (bif Nat.ble i 5587 then .alpha [2] [6, 10, 19, 20, 21, 22]
 else (bif Nat.ble i 5588 then .alpha [2] [7, 8, 9, 10, 20, 21]
 else .alpha [2] [7, 8, 9, 10, 20, 22])))
 else (bif Nat.ble i 5592 then (bif Nat.ble i 5590 then .alpha [2] [7, 8, 9, 10, 21, 22]
 else (bif Nat.ble i 5591 then .alpha [2] [7, 8, 10, 19, 20, 22]
 else .alpha [2] [7, 8, 10, 19, 21, 22]))
 else (bif Nat.ble i 5593 then .alpha [2] [7, 8, 10, 20, 21, 22]
 else (bif Nat.ble i 5594 then .alpha [2] [7, 8, 19, 20, 21, 22]
 else .alpha [2] [7, 9, 10, 19, 21, 22]))))
 else (bif Nat.ble i 5601 then (bif Nat.ble i 5598 then (bif Nat.ble i 5596 then .alpha [2] [7, 9, 10, 20, 21, 22]
 else (bif Nat.ble i 5597 then .alpha [2] [7, 9, 19, 20, 21, 22]
 else .alpha [2] [8, 9, 10, 19, 20, 21]))
 else (bif Nat.ble i 5599 then .alpha [2] [8, 9, 10, 19, 20, 22]
 else (bif Nat.ble i 5600 then .alpha [2] [8, 9, 10, 19, 21, 22]
 else .alpha [2] [8, 9, 10, 20, 21, 22])))
 else (bif Nat.ble i 5604 then (bif Nat.ble i 5602 then .alpha [2] [8, 9, 19, 20, 21, 22]
 else (bif Nat.ble i 5603 then .alpha [2] [8, 10, 19, 20, 21, 22]
 else .alpha [2] [9, 10, 19, 20, 21, 22]))
 else (bif Nat.ble i 5605 then .alpha [3] [0, 1, 2, 3, 23, 24]
 else (bif Nat.ble i 5606 then .alpha [3] [0, 1, 2, 4, 23, 24]
 else .alpha [3] [0, 1, 2, 4, 24, 25])))))
 else (bif Nat.ble i 5619 then (bif Nat.ble i 5613 then (bif Nat.ble i 5610 then (bif Nat.ble i 5608 then .alpha [3] [0, 1, 2, 7, 23, 24]
 else (bif Nat.ble i 5609 then .alpha [3] [0, 1, 2, 8, 23, 24]
 else .alpha [3] [0, 1, 2, 23, 24, 25]))
 else (bif Nat.ble i 5611 then .alpha [3] [0, 1, 3, 4, 23, 24]
 else (bif Nat.ble i 5612 then .alpha [3] [0, 1, 3, 5, 23, 24]
 else .alpha [3] [0, 1, 3, 5, 23, 25])))
 else (bif Nat.ble i 5616 then (bif Nat.ble i 5614 then .alpha [3] [0, 1, 3, 6, 23, 24]
 else (bif Nat.ble i 5615 then .alpha [3] [0, 1, 3, 10, 23, 24]
 else .alpha [3] [0, 1, 4, 8, 23, 24]))
 else (bif Nat.ble i 5617 then .alpha [3] [0, 1, 4, 9, 23, 24]
 else (bif Nat.ble i 5618 then .alpha [3] [0, 1, 4, 10, 23, 24]
 else .alpha [3] [0, 1, 5, 6, 23, 24]))))
 else (bif Nat.ble i 5625 then (bif Nat.ble i 5622 then (bif Nat.ble i 5620 then .alpha [3] [0, 1, 5, 9, 23, 24]
 else (bif Nat.ble i 5621 then .alpha [3] [0, 1, 5, 10, 23, 24]
 else .alpha [3] [0, 1, 6, 7, 23, 24]))
 else (bif Nat.ble i 5623 then .alpha [3] [0, 2, 3, 4, 23, 24]
 else (bif Nat.ble i 5624 then .alpha [3] [0, 2, 3, 5, 23, 24]
 else .alpha [3] [0, 2, 3, 10, 23, 24])))
 else (bif Nat.ble i 5628 then (bif Nat.ble i 5626 then .alpha [3] [0, 2, 4, 10, 23, 24]
 else (bif Nat.ble i 5627 then .alpha [3] [0, 2, 5, 6, 23, 24]
 else .alpha [3] [0, 2, 5, 8, 23, 24]))
 else (bif Nat.ble i 5629 then .alpha [3] [0, 2, 5, 9, 23, 24]
 else (bif Nat.ble i 5630 then .alpha [3] [0, 2, 5, 10, 23, 24]
 else .alpha [3] [0, 2, 6, 8, 23, 24]))))))

private def why1536 (i : Nat) : Reason :=
 (bif Nat.ble i 5655 then (bif Nat.ble i 5643 then (bif Nat.ble i 5637 then (bif Nat.ble i 5634 then (bif Nat.ble i 5632 then .alpha [3] [0, 3, 4, 10, 23, 24]
 else (bif Nat.ble i 5633 then .alpha [3] [0, 3, 6, 7, 23, 24]
 else .alpha [3] [0, 4, 5, 9, 23, 24]))
 else (bif Nat.ble i 5635 then .alpha [3] [0, 4, 6, 10, 23, 24]
 else (bif Nat.ble i 5636 then .alpha [3] [0, 4, 6, 10, 24, 25]
 else .alpha [3] [1, 2, 3, 6, 23, 25])))
 else (bif Nat.ble i 5640 then (bif Nat.ble i 5638 then .alpha [3] [1, 2, 3, 7, 23, 25]
 else (bif Nat.ble i 5639 then .alpha [3] [1, 2, 3, 7, 24, 25]
 else .alpha [3] [1, 2, 3, 8, 24, 25]))
 else (bif Nat.ble i 5641 then .alpha [3] [1, 2, 4, 7, 23, 25]
 else (bif Nat.ble i 5642 then .alpha [3] [1, 2, 4, 7, 23, 26]
 else .alpha [3] [1, 2, 4, 7, 24, 25]))))
 else (bif Nat.ble i 5649 then (bif Nat.ble i 5646 then (bif Nat.ble i 5644 then .alpha [3] [1, 2, 4, 9, 23, 25]
 else (bif Nat.ble i 5645 then .alpha [3] [1, 2, 4, 9, 24, 25]
 else .alpha [3] [1, 2, 5, 6, 25, 26]))
 else (bif Nat.ble i 5647 then .alpha [3] [1, 2, 6, 8, 23, 25]
 else (bif Nat.ble i 5648 then .alpha [3] [1, 2, 6, 8, 24, 25]
 else .alpha [3] [1, 2, 6, 10, 24, 25])))
 else (bif Nat.ble i 5652 then (bif Nat.ble i 5650 then .alpha [3] [1, 2, 6, 10, 25, 26]
 else (bif Nat.ble i 5651 then .alpha [3] [1, 2, 6, 23, 25, 26]
 else .alpha [3] [1, 2, 7, 8, 23, 25]))
 else (bif Nat.ble i 5653 then .alpha [3] [1, 2, 7, 8, 24, 25]
 else (bif Nat.ble i 5654 then .alpha [3] [1, 2, 7, 8, 25, 26]
 else .alpha [3] [1, 2, 7, 10, 23, 25])))))
 else (bif Nat.ble i 5667 then (bif Nat.ble i 5661 then (bif Nat.ble i 5658 then (bif Nat.ble i 5656 then .alpha [3] [1, 2, 7, 10, 24, 25]
 else (bif Nat.ble i 5657 then .alpha [3] [1, 2, 7, 24, 25, 26]
 else .alpha [3] [1, 2, 8, 9, 25, 26]))
 else (bif Nat.ble i 5659 then .alpha [3] [1, 2, 8, 23, 24, 25]
 else (bif Nat.ble i 5660 then .alpha [3] [1, 2, 23, 24, 25, 26]
 else .alpha [3] [1, 3, 4, 7, 24, 25])))
 else (bif Nat.ble i 5664 then (bif Nat.ble i 5662 then .alpha [3] [1, 3, 5, 6, 25, 26]
 else (bif Nat.ble i 5663 then .alpha [3] [1, 3, 5, 7, 23, 25]
 else .alpha [3] [1, 3, 5, 8, 24, 25]))
 else (bif Nat.ble i 5665 then .alpha [3] [1, 3, 6, 7, 23, 25]
 else (bif Nat.ble i 5666 then .alpha [3] [1, 3, 6, 7, 24, 25]
 else .alpha [3] [1, 3, 6, 7, 25, 26]))))
 else (bif Nat.ble i 5673 then (bif Nat.ble i 5670 then (bif Nat.ble i 5668 then .alpha [3] [1, 3, 6, 9, 23, 26]
 else (bif Nat.ble i 5669 then .alpha [3] [1, 3, 6, 10, 25, 26]
 else .alpha [3] [1, 3, 7, 8, 24, 25]))
 else (bif Nat.ble i 5671 then .alpha [3] [1, 3, 7, 9, 24, 25]
 else (bif Nat.ble i 5672 then .alpha [3] [1, 3, 7, 10, 23, 26]
 else .alpha [3] [1, 3, 7, 10, 24, 25])))
 else (bif Nat.ble i 5676 then (bif Nat.ble i 5674 then .alpha [3] [1, 4, 6, 7, 24, 25]
 else (bif Nat.ble i 5675 then .alpha [3] [1, 4, 6, 7, 25, 26]
 else .alpha [3] [1, 4, 6, 8, 23, 25]))
 else (bif Nat.ble i 5677 then .alpha [3] [1, 4, 6, 8, 23, 26]
 else (bif Nat.ble i 5678 then .alpha [3] [1, 4, 6, 8, 24, 25]
 else .alpha [3] [1, 4, 7, 8, 23, 25]))))))

private def why1584 (i : Nat) : Reason :=
 (bif Nat.ble i 5703 then (bif Nat.ble i 5691 then (bif Nat.ble i 5685 then (bif Nat.ble i 5682 then (bif Nat.ble i 5680 then .alpha [3] [1, 4, 7, 8, 24, 25]
 else (bif Nat.ble i 5681 then .alpha [3] [1, 4, 7, 8, 25, 26]
 else .alpha [3] [1, 4, 7, 9, 23, 25]))
 else (bif Nat.ble i 5683 then .alpha [3] [1, 4, 7, 9, 23, 26]
 else (bif Nat.ble i 5684 then .alpha [3] [1, 4, 7, 9, 24, 25]
 else .alpha [3] [1, 4, 8, 10, 23, 26])))
 else (bif Nat.ble i 5688 then (bif Nat.ble i 5686 then .alpha [3] [1, 4, 8, 10, 24, 25]
 else (bif Nat.ble i 5687 then .alpha [3] [1, 4, 8, 10, 24, 26]
 else .alpha [3] [1, 4, 8, 10, 25, 26]))
 else (bif Nat.ble i 5689 then .alpha [3] [1, 4, 9, 10, 24, 25]
 else (bif Nat.ble i 5690 then .alpha [3] [1, 4, 9, 10, 25, 26]
 else .alpha [3] [1, 4, 9, 24, 25, 26]))))
 else (bif Nat.ble i 5697 then (bif Nat.ble i 5694 then (bif Nat.ble i 5692 then .alpha [3] [1, 4, 10, 23, 24, 25]
 else (bif Nat.ble i 5693 then .alpha [3] [1, 4, 10, 23, 24, 26]
 else .alpha [3] [1, 4, 23, 24, 25, 26]))
 else (bif Nat.ble i 5695 then .alpha [3] [1, 5, 6, 8, 24, 25]
 else (bif Nat.ble i 5696 then .alpha [3] [1, 5, 7, 9, 23, 26]
 else .alpha [3] [1, 5, 7, 9, 24, 25])))
 else (bif Nat.ble i 5700 then (bif Nat.ble i 5698 then .alpha [3] [1, 5, 8, 9, 25, 26]
 else (bif Nat.ble i 5699 then .alpha [3] [1, 5, 9, 10, 24, 25]
 else .alpha [3] [1, 5, 9, 23, 24, 25]))
 else (bif Nat.ble i 5701 then .alpha [3] [1, 5, 9, 23, 25, 26]
 else (bif Nat.ble i 5702 then .alpha [3] [1, 5, 9, 24, 25, 26]
 else .alpha [3] [1, 5, 10, 23, 24, 25])))))
 else (bif Nat.ble i 5715 then (bif Nat.ble i 5709 then (bif Nat.ble i 5706 then (bif Nat.ble i 5704 then .alpha [3] [1, 6, 7, 8, 23, 25]
 else (bif Nat.ble i 5705 then .alpha [3] [1, 6, 7, 8, 24, 25]
 else .alpha [3] [1, 6, 7, 8, 25, 26]))
 else (bif Nat.ble i 5707 then .alpha [3] [1, 6, 7, 23, 25, 26]
 else (bif Nat.ble i 5708 then .alpha [3] [1, 6, 7, 24, 25, 26]
 else .alpha [3] [1, 6, 8, 9, 25, 26])))
 else (bif Nat.ble i 5712 then (bif Nat.ble i 5710 then .alpha [3] [1, 6, 10, 23, 25, 26]
 else (bif Nat.ble i 5711 then .alpha [3] [1, 6, 10, 24, 25, 26]
 else .alpha [3] [1, 7, 8, 24, 25, 26]))
 else (bif Nat.ble i 5713 then .alpha [3] [1, 7, 9, 23, 25, 26]
 else (bif Nat.ble i 5714 then .alpha [3] [1, 8, 9, 23, 25, 26]
 else .alpha [3] [1, 9, 10, 23, 25, 26]))))
 else (bif Nat.ble i 5721 then (bif Nat.ble i 5718 then (bif Nat.ble i 5716 then .alpha [3] [2, 3, 5, 7, 23, 25]
 else (bif Nat.ble i 5717 then .alpha [3] [2, 3, 5, 7, 23, 26]
 else .alpha [3] [2, 3, 5, 7, 24, 25]))
 else (bif Nat.ble i 5719 then .alpha [3] [2, 3, 5, 9, 23, 25]
 else (bif Nat.ble i 5720 then .alpha [3] [2, 3, 5, 9, 23, 26]
 else .alpha [3] [2, 3, 5, 9, 24, 25])))
 else (bif Nat.ble i 5724 then (bif Nat.ble i 5722 then .alpha [3] [2, 3, 6, 8, 24, 25]
 else (bif Nat.ble i 5723 then .alpha [3] [2, 3, 6, 10, 24, 25]
 else .alpha [3] [2, 3, 7, 8, 24, 25]))
 else (bif Nat.ble i 5725 then .alpha [3] [2, 3, 7, 8, 24, 26]
 else (bif Nat.ble i 5726 then .alpha [3] [2, 3, 7, 9, 23, 25]
 else .alpha [3] [2, 3, 7, 9, 23, 26]))))))

private def why1632 (i : Nat) : Reason :=
 (bif Nat.ble i 5751 then (bif Nat.ble i 5739 then (bif Nat.ble i 5733 then (bif Nat.ble i 5730 then (bif Nat.ble i 5728 then .alpha [3] [2, 3, 7, 9, 24, 25]
 else (bif Nat.ble i 5729 then .alpha [3] [2, 3, 7, 10, 24, 26]
 else .alpha [3] [2, 3, 7, 23, 25, 26]))
 else (bif Nat.ble i 5731 then .alpha [3] [2, 3, 8, 10, 23, 25]
 else (bif Nat.ble i 5732 then .alpha [3] [2, 3, 8, 10, 24, 25]
 else .alpha [3] [2, 3, 8, 10, 24, 26])))
 else (bif Nat.ble i 5736 then (bif Nat.ble i 5734 then .alpha [3] [2, 4, 6, 23, 24, 25]
 else (bif Nat.ble i 5735 then .alpha [3] [2, 4, 7, 8, 23, 26]
 else .alpha [3] [2, 4, 7, 8, 24, 25]))
 else (bif Nat.ble i 5737 then .alpha [3] [2, 4, 8, 9, 23, 26]
 else (bif Nat.ble i 5738 then .alpha [3] [2, 4, 8, 9, 24, 26]
 else .alpha [3] [2, 4, 8, 10, 24, 25]))))
 else (bif Nat.ble i 5745 then (bif Nat.ble i 5742 then (bif Nat.ble i 5740 then .alpha [3] [2, 4, 8, 10, 24, 26]
 else (bif Nat.ble i 5741 then .alpha [3] [2, 4, 8, 10, 25, 26]
 else .alpha [3] [2, 4, 10, 24, 25, 26]))
 else (bif Nat.ble i 5743 then .alpha [3] [2, 5, 6, 7, 23, 25]
 else (bif Nat.ble i 5744 then .alpha [3] [2, 5, 6, 7, 23, 26]
 else .alpha [3] [2, 5, 6, 7, 24, 25])))
 else (bif Nat.ble i 5748 then (bif Nat.ble i 5746 then .alpha [3] [2, 5, 6, 7, 24, 26]
 else (bif Nat.ble i 5747 then .alpha [3] [2, 5, 6, 8, 24, 25]
 else .alpha [3] [2, 5, 6, 8, 24, 26]))
 else (bif Nat.ble i 5749 then .alpha [3] [2, 5, 6, 9, 24, 25]
 else (bif Nat.ble i 5750 then .alpha [3] [2, 5, 6, 9, 24, 26]
 else .alpha [3] [2, 5, 7, 8, 23, 25])))))
 else (bif Nat.ble i 5763 then (bif Nat.ble i 5757 then (bif Nat.ble i 5754 then (bif Nat.ble i 5752 then .alpha [3] [2, 5, 7, 10, 23, 26]
 else (bif Nat.ble i 5753 then .alpha [3] [2, 5, 8, 9, 23, 26]
 else .alpha [3] [2, 5, 9, 23, 25, 26]))
 else (bif Nat.ble i 5755 then .alpha [3] [2, 6, 7, 8, 24, 25]
 else (bif Nat.ble i 5756 then .alpha [3] [2, 6, 7, 9, 24, 26]
 else .alpha [3] [2, 6, 7, 9, 25, 26])))
 else (bif Nat.ble i 5760 then (bif Nat.ble i 5758 then .alpha [3] [2, 6, 8, 9, 24, 26]
 else (bif Nat.ble i 5759 then .alpha [3] [2, 6, 8, 9, 25, 26]
 else .alpha [3] [2, 6, 10, 23, 25, 26]))
 else (bif Nat.ble i 5761 then .alpha [3] [2, 6, 10, 24, 25, 26]
 else (bif Nat.ble i 5762 then .alpha [3] [2, 7, 8, 23, 25, 26]
 else .alpha [3] [2, 7, 8, 24, 25, 26]))))
 else (bif Nat.ble i 5769 then (bif Nat.ble i 5766 then (bif Nat.ble i 5764 then .alpha [3] [2, 7, 9, 23, 25, 26]
 else (bif Nat.ble i 5765 then .alpha [3] [2, 8, 9, 23, 25, 26]
 else .alpha [3] [2, 8, 10, 23, 24, 25]))
 else (bif Nat.ble i 5767 then .alpha [3] [2, 8, 10, 24, 25, 26]
 else (bif Nat.ble i 5768 then .alpha [3] [3, 5, 7, 8, 23, 26]
 else .alpha [3] [3, 5, 7, 8, 24, 25])))
 else (bif Nat.ble i 5772 then (bif Nat.ble i 5770 then .alpha [3] [3, 5, 7, 8, 24, 26]
 else (bif Nat.ble i 5771 then .alpha [3] [3, 5, 7, 8, 25, 26]
 else .alpha [3] [3, 5, 7, 9, 24, 25]))
 else (bif Nat.ble i 5773 then .alpha [3] [3, 5, 7, 9, 25, 26]
 else (bif Nat.ble i 5774 then .alpha [3] [3, 5, 7, 10, 24, 26]
 else .alpha [3] [3, 5, 8, 9, 24, 25]))))))

private def why1680 (i : Nat) : Reason :=
 (bif Nat.ble i 5799 then (bif Nat.ble i 5787 then (bif Nat.ble i 5781 then (bif Nat.ble i 5778 then (bif Nat.ble i 5776 then .alpha [3] [3, 5, 8, 10, 23, 25]
 else (bif Nat.ble i 5777 then .alpha [3] [3, 5, 8, 10, 23, 26]
 else .alpha [3] [3, 5, 8, 10, 24, 25]))
 else (bif Nat.ble i 5779 then .alpha [3] [3, 5, 8, 10, 24, 26]
 else (bif Nat.ble i 5780 then .alpha [3] [3, 6, 7, 10, 25, 26]
 else .alpha [3] [3, 6, 7, 23, 25, 26])))
 else (bif Nat.ble i 5784 then (bif Nat.ble i 5782 then .alpha [3] [3, 7, 8, 9, 25, 26]
 else (bif Nat.ble i 5783 then .alpha [3] [3, 7, 8, 23, 25, 26]
 else .alpha [3] [3, 7, 8, 24, 25, 26]))
 else (bif Nat.ble i 5785 then .alpha [3] [3, 7, 9, 10, 24, 26]
 else (bif Nat.ble i 5786 then .alpha [3] [3, 7, 9, 24, 25, 26]
 else .alpha [3] [3, 9, 10, 24, 25, 26]))))
 else (bif Nat.ble i 5793 then (bif Nat.ble i 5790 then (bif Nat.ble i 5788 then .alpha [3] [4, 5, 6, 8, 23, 26]
 else (bif Nat.ble i 5789 then .alpha [3] [4, 5, 6, 8, 24, 26]
 else .alpha [3] [4, 5, 6, 9, 24, 25]))
 else (bif Nat.ble i 5791 then .alpha [3] [4, 5, 6, 9, 24, 26]
 else (bif Nat.ble i 5792 then .alpha [3] [4, 5, 7, 10, 24, 26]
 else .alpha [3] [4, 5, 9, 23, 24, 26])))
 else (bif Nat.ble i 5796 then (bif Nat.ble i 5794 then .alpha [3] [4, 6, 7, 9, 23, 26]
 else (bif Nat.ble i 5795 then .alpha [3] [4, 6, 7, 9, 24, 25]
 else .alpha [3] [4, 6, 7, 9, 24, 26]))
 else (bif Nat.ble i 5797 then .alpha [3] [4, 6, 7, 10, 24, 26]
 else (bif Nat.ble i 5798 then .alpha [3] [4, 6, 8, 9, 23, 26]
 else .alpha [3] [4, 6, 8, 10, 24, 25])))))
 else (bif Nat.ble i 5811 then (bif Nat.ble i 5805 then (bif Nat.ble i 5802 then (bif Nat.ble i 5800 then .alpha [3] [4, 6, 8, 10, 24, 26]
 else (bif Nat.ble i 5801 then .alpha [3] [4, 6, 8, 10, 25, 26]
 else .alpha [3] [4, 6, 9, 10, 24, 25]))
 else (bif Nat.ble i 5803 then .alpha [3] [4, 6, 9, 10, 25, 26]
 else (bif Nat.ble i 5804 then .alpha [3] [4, 6, 9, 23, 24, 26]
 else .alpha [3] [4, 6, 10, 23, 24, 26])))
 else (bif Nat.ble i 5808 then (bif Nat.ble i 5806 then .alpha [3] [4, 7, 8, 9, 25, 26]
 else (bif Nat.ble i 5807 then .alpha [3] [4, 8, 9, 10, 23, 26]
 else .alpha [3] [4, 8, 9, 10, 24, 26]))
 else (bif Nat.ble i 5809 then .alpha [3] [4, 8, 9, 10, 25, 26]
 else (bif Nat.ble i 5810 then .alpha [3] [4, 9, 10, 23, 24, 26]
 else .alpha [3] [4, 9, 10, 24, 25, 26]))))
 else (bif Nat.ble i 5817 then (bif Nat.ble i 5814 then (bif Nat.ble i 5812 then .alpha [3] [4, 9, 23, 24, 25, 26]
 else (bif Nat.ble i 5813 then .alpha [3] [5, 6, 7, 8, 24, 26]
 else .alpha [3] [5, 6, 7, 8, 25, 26]))
 else (bif Nat.ble i 5815 then .alpha [3] [5, 6, 7, 9, 23, 26]
 else (bif Nat.ble i 5816 then .alpha [3] [5, 6, 7, 9, 24, 26]
 else .alpha [3] [5, 6, 7, 24, 25, 26])))
 else (bif Nat.ble i 5820 then (bif Nat.ble i 5818 then .alpha [3] [5, 6, 8, 9, 24, 26]
 else (bif Nat.ble i 5819 then .alpha [3] [5, 6, 8, 10, 25, 26]
 else .alpha [3] [5, 6, 9, 23, 24, 26]))
 else (bif Nat.ble i 5821 then .alpha [3] [5, 6, 9, 23, 25, 26]
 else (bif Nat.ble i 5822 then .alpha [3] [5, 6, 9, 24, 25, 26]
 else .alpha [3] [5, 7, 8, 9, 25, 26]))))))

private def why1728 (i : Nat) : Reason :=
 (bif Nat.ble i 5847 then (bif Nat.ble i 5835 then (bif Nat.ble i 5829 then (bif Nat.ble i 5826 then (bif Nat.ble i 5824 then .alpha [3] [5, 7, 8, 10, 24, 25]
 else (bif Nat.ble i 5825 then .alpha [3] [5, 7, 8, 10, 24, 26]
 else .alpha [3] [5, 7, 8, 23, 25, 26]))
 else (bif Nat.ble i 5827 then .alpha [3] [5, 8, 9, 10, 25, 26]
 else (bif Nat.ble i 5828 then .alpha [3] [5, 8, 9, 24, 25, 26]
 else .alpha [3] [5, 9, 10, 24, 25, 26])))
 else (bif Nat.ble i 5832 then (bif Nat.ble i 5830 then .alpha [3] [6, 7, 8, 9, 25, 26]
 else (bif Nat.ble i 5831 then .alpha [3] [6, 7, 8, 10, 24, 26]
 else .alpha [3] [6, 7, 8, 24, 25, 26]))
 else (bif Nat.ble i 5833 then .alpha [3] [6, 7, 9, 23, 25, 26]
 else (bif Nat.ble i 5834 then .alpha [3] [6, 7, 9, 24, 25, 26]
 else .alpha [3] [6, 7, 10, 24, 25, 26]))))
 else (bif Nat.ble i 5841 then (bif Nat.ble i 5838 then (bif Nat.ble i 5836 then .alpha [3] [6, 8, 9, 10, 25, 26]
 else (bif Nat.ble i 5837 then .alpha [3] [6, 8, 10, 24, 25, 26]
 else .alpha [3] [7, 8, 9, 23, 25, 26]))
 else (bif Nat.ble i 5839 then .alpha [3] [7, 8, 9, 24, 25, 26]
 else (bif Nat.ble i 5840 then .alpha [3] [7, 9, 10, 24, 25, 26]
 else .alpha [3] [8, 9, 10, 24, 25, 26])))
 else (bif Nat.ble i 5844 then (bif Nat.ble i 5842 then .alpha [0, 1] [0, 1, 2, 11, 12, 15, 16]
 else (bif Nat.ble i 5843 then .alpha [0, 1] [0, 1, 3, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 1, 4, 11, 12, 15, 16]))
 else (bif Nat.ble i 5845 then .alpha [0, 1] [0, 1, 4, 11, 12, 15, 17]
 else (bif Nat.ble i 5846 then .alpha [0, 1] [0, 1, 4, 12, 13, 15, 16]
 else .alpha [0, 1] [0, 1, 4, 12, 13, 15, 17])))))
 else (bif Nat.ble i 5859 then (bif Nat.ble i 5853 then (bif Nat.ble i 5850 then (bif Nat.ble i 5848 then .alpha [0, 1] [0, 1, 5, 11, 12, 15, 16]
 else (bif Nat.ble i 5849 then .alpha [0, 1] [0, 1, 5, 11, 12, 16, 17]
 else .alpha [0, 1] [0, 1, 5, 11, 13, 15, 16]))
 else (bif Nat.ble i 5851 then .alpha [0, 1] [0, 1, 5, 11, 13, 16, 17]
 else (bif Nat.ble i 5852 then .alpha [0, 1] [0, 1, 6, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 1, 7, 11, 12, 15, 16])))
 else (bif Nat.ble i 5856 then (bif Nat.ble i 5854 then .alpha [0, 1] [0, 1, 8, 11, 12, 15, 16]
 else (bif Nat.ble i 5855 then .alpha [0, 1] [0, 1, 9, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 2, 3, 11, 12, 15, 16]))
 else (bif Nat.ble i 5857 then .alpha [0, 1] [0, 2, 3, 11, 12, 16, 17]
 else (bif Nat.ble i 5858 then .alpha [0, 1] [0, 2, 3, 11, 13, 15, 17]
 else .alpha [0, 1] [0, 2, 3, 11, 13, 16, 17]))))
 else (bif Nat.ble i 5865 then (bif Nat.ble i 5862 then (bif Nat.ble i 5860 then .alpha [0, 1] [0, 2, 3, 12, 13, 16, 17]
 else (bif Nat.ble i 5861 then .alpha [0, 1] [0, 2, 4, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 2, 4, 12, 13, 15, 16]))
 else (bif Nat.ble i 5863 then .alpha [0, 1] [0, 2, 4, 12, 13, 16, 17]
 else (bif Nat.ble i 5864 then .alpha [0, 1] [0, 2, 5, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 2, 5, 12, 13, 16, 17])))
 else (bif Nat.ble i 5868 then (bif Nat.ble i 5866 then .alpha [0, 1] [0, 2, 6, 11, 13, 15, 18]
 else (bif Nat.ble i 5867 then .alpha [0, 1] [0, 2, 7, 11, 12, 15, 17]
 else .alpha [0, 1] [0, 2, 7, 11, 13, 15, 16]))
 else (bif Nat.ble i 5869 then .alpha [0, 1] [0, 2, 7, 11, 13, 16, 17]
 else (bif Nat.ble i 5870 then .alpha [0, 1] [0, 2, 7, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 2, 7, 12, 13, 17, 18]))))))

private def why1776 (i : Nat) : Reason :=
 (bif Nat.ble i 5895 then (bif Nat.ble i 5883 then (bif Nat.ble i 5877 then (bif Nat.ble i 5874 then (bif Nat.ble i 5872 then .alpha [0, 1] [0, 2, 8, 11, 12, 15, 17]
 else (bif Nat.ble i 5873 then .alpha [0, 1] [0, 2, 8, 11, 12, 16, 17]
 else .alpha [0, 1] [0, 2, 8, 11, 13, 15, 16]))
 else (bif Nat.ble i 5875 then .alpha [0, 1] [0, 2, 8, 11, 13, 15, 17]
 else (bif Nat.ble i 5876 then .alpha [0, 1] [0, 2, 8, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 2, 8, 12, 13, 16, 17])))
 else (bif Nat.ble i 5880 then (bif Nat.ble i 5878 then .alpha [0, 1] [0, 2, 8, 12, 13, 17, 18]
 else (bif Nat.ble i 5879 then .alpha [0, 1] [0, 2, 9, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 2, 9, 11, 12, 16, 17]))
 else (bif Nat.ble i 5881 then .alpha [0, 1] [0, 2, 9, 11, 13, 15, 16]
 else (bif Nat.ble i 5882 then .alpha [0, 1] [0, 2, 9, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 2, 9, 12, 13, 15, 16]))))
 else (bif Nat.ble i 5889 then (bif Nat.ble i 5886 then (bif Nat.ble i 5884 then .alpha [0, 1] [0, 2, 9, 12, 13, 16, 17]
 else (bif Nat.ble i 5885 then .alpha [0, 1] [0, 2, 9, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 2, 9, 13, 14, 16, 17]))
 else (bif Nat.ble i 5887 then .alpha [0, 1] [0, 2, 11, 12, 13, 16, 17]
 else (bif Nat.ble i 5888 then .alpha [0, 1] [0, 2, 11, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 3, 4, 12, 13, 16, 17])))
 else (bif Nat.ble i 5892 then (bif Nat.ble i 5890 then .alpha [0, 1] [0, 3, 5, 11, 13, 15, 16]
 else (bif Nat.ble i 5891 then .alpha [0, 1] [0, 3, 5, 11, 13, 15, 17]
 else .alpha [0, 1] [0, 3, 6, 11, 13, 15, 16]))
 else (bif Nat.ble i 5893 then .alpha [0, 1] [0, 3, 6, 11, 13, 16, 17]
 else (bif Nat.ble i 5894 then .alpha [0, 1] [0, 3, 6, 11, 13, 16, 18]
 else .alpha [0, 1] [0, 3, 7, 12, 13, 16, 17])))))
 else (bif Nat.ble i 5907 then (bif Nat.ble i 5901 then (bif Nat.ble i 5898 then (bif Nat.ble i 5896 then .alpha [0, 1] [0, 3, 7, 12, 13, 17, 18]
 else (bif Nat.ble i 5897 then .alpha [0, 1] [0, 3, 8, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 3, 8, 12, 13, 15, 17]))
 else (bif Nat.ble i 5899 then .alpha [0, 1] [0, 3, 8, 12, 13, 16, 18]
 else (bif Nat.ble i 5900 then .alpha [0, 1] [0, 3, 9, 11, 12, 15, 16]
 else .alpha [0, 1] [0, 3, 9, 11, 13, 16, 17])))
 else (bif Nat.ble i 5904 then (bif Nat.ble i 5902 then .alpha [0, 1] [0, 3, 9, 11, 14, 15, 17]
 else (bif Nat.ble i 5903 then .alpha [0, 1] [0, 3, 9, 12, 13, 15, 17]
 else .alpha [0, 1] [0, 3, 9, 12, 13, 16, 17]))
 else (bif Nat.ble i 5905 then .alpha [0, 1] [0, 3, 9, 12, 13, 16, 18]
 else (bif Nat.ble i 5906 then .alpha [0, 1] [0, 3, 9, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 3, 9, 12, 14, 16, 17]))))
 else (bif Nat.ble i 5913 then (bif Nat.ble i 5910 then (bif Nat.ble i 5908 then .alpha [0, 1] [0, 3, 10, 12, 13, 15, 17]
 else (bif Nat.ble i 5909 then .alpha [0, 1] [0, 4, 5, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 4, 5, 12, 13, 17, 18]))
 else (bif Nat.ble i 5911 then .alpha [0, 1] [0, 4, 5, 13, 14, 16, 17]
 else (bif Nat.ble i 5912 then .alpha [0, 1] [0, 4, 6, 11, 12, 15, 17]
 else .alpha [0, 1] [0, 4, 6, 11, 13, 16, 17])))
 else (bif Nat.ble i 5916 then (bif Nat.ble i 5914 then .alpha [0, 1] [0, 4, 6, 12, 13, 15, 17]
 else (bif Nat.ble i 5915 then .alpha [0, 1] [0, 4, 6, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 4, 7, 11, 13, 16, 17]))
 else (bif Nat.ble i 5917 then .alpha [0, 1] [0, 4, 7, 12, 13, 16, 17]
 else (bif Nat.ble i 5918 then .alpha [0, 1] [0, 4, 8, 11, 12, 16, 17]
 else .alpha [0, 1] [0, 4, 8, 11, 13, 16, 17]))))))

private def why1824 (i : Nat) : Reason :=
 (bif Nat.ble i 5943 then (bif Nat.ble i 5931 then (bif Nat.ble i 5925 then (bif Nat.ble i 5922 then (bif Nat.ble i 5920 then .alpha [0, 1] [0, 4, 8, 12, 13, 15, 17]
 else (bif Nat.ble i 5921 then .alpha [0, 1] [0, 4, 8, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 4, 9, 12, 13, 16, 17]))
 else (bif Nat.ble i 5923 then .alpha [0, 1] [0, 4, 9, 12, 13, 17, 18]
 else (bif Nat.ble i 5924 then .alpha [0, 1] [0, 4, 10, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 4, 10, 12, 13, 16, 18])))
 else (bif Nat.ble i 5928 then (bif Nat.ble i 5926 then .alpha [0, 1] [0, 4, 10, 12, 13, 17, 18]
 else (bif Nat.ble i 5927 then .alpha [0, 1] [0, 4, 10, 13, 14, 16, 17]
 else .alpha [0, 1] [0, 5, 6, 11, 13, 15, 17]))
 else (bif Nat.ble i 5929 then .alpha [0, 1] [0, 5, 6, 11, 13, 16, 17]
 else (bif Nat.ble i 5930 then .alpha [0, 1] [0, 5, 6, 12, 13, 15, 17]
 else .alpha [0, 1] [0, 5, 6, 12, 13, 16, 17]))))
 else (bif Nat.ble i 5937 then (bif Nat.ble i 5934 then (bif Nat.ble i 5932 then .alpha [0, 1] [0, 5, 6, 12, 13, 16, 18]
 else (bif Nat.ble i 5933 then .alpha [0, 1] [0, 5, 7, 11, 13, 15, 17]
 else .alpha [0, 1] [0, 5, 7, 11, 13, 16, 17]))
 else (bif Nat.ble i 5935 then .alpha [0, 1] [0, 5, 7, 12, 13, 15, 17]
 else (bif Nat.ble i 5936 then .alpha [0, 1] [0, 5, 7, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 5, 8, 11, 13, 15, 16])))
 else (bif Nat.ble i 5940 then (bif Nat.ble i 5938 then .alpha [0, 1] [0, 5, 8, 12, 13, 15, 16]
 else (bif Nat.ble i 5939 then .alpha [0, 1] [0, 5, 8, 12, 13, 15, 17]
 else .alpha [0, 1] [0, 5, 8, 12, 13, 16, 17]))
 else (bif Nat.ble i 5941 then .alpha [0, 1] [0, 5, 8, 12, 13, 17, 18]
 else (bif Nat.ble i 5942 then .alpha [0, 1] [0, 5, 8, 13, 14, 16, 17]
 else .alpha [0, 1] [0, 5, 9, 11, 13, 16, 17])))))
 else (bif Nat.ble i 5955 then (bif Nat.ble i 5949 then (bif Nat.ble i 5946 then (bif Nat.ble i 5944 then .alpha [0, 1] [0, 5, 9, 12, 13, 15, 17]
 else (bif Nat.ble i 5945 then .alpha [0, 1] [0, 5, 9, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 5, 9, 12, 13, 17, 18]))
 else (bif Nat.ble i 5947 then .alpha [0, 1] [0, 5, 10, 11, 13, 16, 17]
 else (bif Nat.ble i 5948 then .alpha [0, 1] [0, 5, 10, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 6, 7, 12, 13, 16, 17])))
 else (bif Nat.ble i 5952 then (bif Nat.ble i 5950 then .alpha [0, 1] [0, 6, 7, 12, 13, 17, 18]
 else (bif Nat.ble i 5951 then .alpha [0, 1] [0, 6, 7, 13, 14, 16, 17]
 else .alpha [0, 1] [0, 6, 8, 11, 13, 16, 17]))
 else (bif Nat.ble i 5953 then .alpha [0, 1] [0, 6, 8, 12, 13, 15, 17]
 else (bif Nat.ble i 5954 then .alpha [0, 1] [0, 6, 8, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 6, 9, 11, 13, 16, 17]))))
 else (bif Nat.ble i 5961 then (bif Nat.ble i 5958 then (bif Nat.ble i 5956 then .alpha [0, 1] [0, 6, 9, 11, 13, 16, 18]
 else (bif Nat.ble i 5957 then .alpha [0, 1] [0, 6, 9, 12, 13, 15, 17]
 else .alpha [0, 1] [0, 6, 9, 12, 13, 16, 17]))
 else (bif Nat.ble i 5959 then .alpha [0, 1] [0, 6, 9, 12, 13, 16, 18]
 else (bif Nat.ble i 5960 then .alpha [0, 1] [0, 6, 9, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 6, 9, 13, 14, 16, 17])))
 else (bif Nat.ble i 5964 then (bif Nat.ble i 5962 then .alpha [0, 1] [0, 6, 10, 12, 13, 15, 17]
 else (bif Nat.ble i 5963 then .alpha [0, 1] [0, 6, 10, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 7, 8, 11, 13, 16, 17]))
 else (bif Nat.ble i 5965 then .alpha [0, 1] [0, 7, 8, 12, 13, 16, 17]
 else (bif Nat.ble i 5966 then .alpha [0, 1] [0, 7, 8, 13, 14, 16, 17]
 else .alpha [0, 1] [0, 7, 9, 11, 13, 17, 18]))))))

private def why1872 (i : Nat) : Reason :=
 (bif Nat.ble i 5991 then (bif Nat.ble i 5979 then (bif Nat.ble i 5973 then (bif Nat.ble i 5970 then (bif Nat.ble i 5968 then .alpha [0, 1] [0, 7, 9, 12, 13, 15, 17]
 else (bif Nat.ble i 5969 then .alpha [0, 1] [0, 7, 9, 12, 13, 16, 17]
 else .alpha [0, 1] [0, 7, 9, 12, 13, 17, 18]))
 else (bif Nat.ble i 5971 then .alpha [0, 1] [0, 7, 10, 11, 12, 15, 16]
 else (bif Nat.ble i 5972 then .alpha [0, 1] [0, 7, 11, 12, 15, 16, 17]
 else .alpha [0, 1] [0, 7, 12, 13, 16, 17, 18])))
 else (bif Nat.ble i 5976 then (bif Nat.ble i 5974 then .alpha [0, 1] [0, 8, 9, 11, 13, 15, 16]
 else (bif Nat.ble i 5975 then .alpha [0, 1] [0, 8, 9, 11, 13, 15, 17]
 else .alpha [0, 1] [0, 8, 9, 11, 13, 16, 17]))
 else (bif Nat.ble i 5977 then .alpha [0, 1] [0, 8, 9, 12, 13, 16, 17]
 else (bif Nat.ble i 5978 then .alpha [0, 1] [0, 8, 10, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 8, 11, 12, 13, 16, 17]))))
 else (bif Nat.ble i 5985 then (bif Nat.ble i 5982 then (bif Nat.ble i 5980 then .alpha [0, 1] [0, 8, 12, 13, 15, 16, 17]
 else (bif Nat.ble i 5981 then .alpha [0, 1] [0, 9, 10, 11, 13, 16, 17]
 else .alpha [0, 1] [0, 9, 10, 12, 13, 16, 17]))
 else (bif Nat.ble i 5983 then .alpha [0, 1] [0, 9, 11, 12, 13, 16, 17]
 else (bif Nat.ble i 5984 then .alpha [0, 1] [0, 9, 11, 12, 13, 17, 18]
 else .alpha [0, 1] [0, 9, 12, 13, 15, 16, 17])))
 else (bif Nat.ble i 5988 then (bif Nat.ble i 5986 then .alpha [0, 1] [0, 9, 12, 13, 15, 17, 18]
 else (bif Nat.ble i 5987 then .alpha [0, 1] [0, 9, 12, 13, 16, 17, 18]
 else .alpha [0, 1] [0, 9, 13, 14, 15, 16, 17]))
 else (bif Nat.ble i 5989 then .alpha [0, 1] [1, 2, 8, 11, 14, 15, 18]
 else (bif Nat.ble i 5990 then .alpha [0, 1] [1, 2, 8, 12, 14, 15, 16]
 else .alpha [0, 1] [1, 3, 5, 11, 14, 16, 18])))))
 else (bif Nat.ble i 6003 then (bif Nat.ble i 5997 then (bif Nat.ble i 5994 then (bif Nat.ble i 5992 then .alpha [0, 1] [1, 3, 7, 11, 14, 15, 16]
 else (bif Nat.ble i 5993 then .alpha [0, 1] [1, 3, 9, 12, 14, 15, 18]
 else .alpha [0, 1] [1, 3, 9, 12, 14, 16, 18]))
 else (bif Nat.ble i 5995 then .alpha [0, 1] [1, 3, 10, 11, 14, 15, 16]
 else (bif Nat.ble i 5996 then .alpha [0, 1] [1, 4, 9, 11, 12, 15, 16]
 else .alpha [0, 1] [1, 4, 9, 12, 13, 15, 18])))
 else (bif Nat.ble i 6000 then (bif Nat.ble i 5998 then .alpha [0, 1] [1, 4, 9, 12, 13, 16, 18]
 else (bif Nat.ble i 5999 then .alpha [0, 1] [1, 4, 9, 12, 14, 16, 18]
 else .alpha [0, 1] [1, 4, 10, 12, 13, 16, 18]))
 else (bif Nat.ble i 6001 then .alpha [0, 1] [1, 5, 7, 11, 14, 15, 16]
 else (bif Nat.ble i 6002 then .alpha [0, 1] [1, 5, 8, 11, 14, 16, 18]
 else .alpha [0, 1] [1, 5, 8, 12, 14, 16, 18]))))
 else (bif Nat.ble i 6009 then (bif Nat.ble i 6006 then (bif Nat.ble i 6004 then .alpha [0, 1] [1, 5, 9, 11, 12, 15, 16]
 else (bif Nat.ble i 6005 then .alpha [0, 1] [1, 5, 9, 11, 14, 15, 16]
 else .alpha [0, 1] [1, 5, 9, 11, 14, 16, 17]))
 else (bif Nat.ble i 6007 then .alpha [0, 1] [1, 5, 9, 12, 14, 16, 17]
 else (bif Nat.ble i 6008 then .alpha [0, 1] [1, 5, 9, 12, 14, 16, 18]
 else .alpha [0, 1] [1, 5, 10, 11, 12, 16, 17])))
 else (bif Nat.ble i 6012 then (bif Nat.ble i 6010 then .alpha [0, 1] [1, 5, 10, 12, 14, 16, 17]
 else (bif Nat.ble i 6011 then .alpha [0, 1] [1, 6, 8, 11, 12, 15, 18]
 else .alpha [0, 1] [1, 7, 10, 11, 12, 15, 18]))
 else (bif Nat.ble i 6013 then .alpha [0, 1] [1, 7, 10, 11, 14, 15, 16]
 else (bif Nat.ble i 6014 then .alpha [0, 1] [1, 7, 11, 12, 14, 15, 18]
 else .alpha [0, 1] [1, 7, 11, 12, 14, 16, 18]))))))

private def why1920 (i : Nat) : Reason :=
 (bif Nat.ble i 6039 then (bif Nat.ble i 6027 then (bif Nat.ble i 6021 then (bif Nat.ble i 6018 then (bif Nat.ble i 6016 then .alpha [0, 1] [1, 7, 11, 14, 15, 16, 18]
 else (bif Nat.ble i 6017 then .alpha [0, 1] [1, 8, 9, 11, 14, 15, 18]
 else .alpha [0, 1] [1, 8, 10, 11, 14, 16, 18]))
 else (bif Nat.ble i 6019 then .alpha [0, 1] [1, 8, 10, 12, 14, 15, 18]
 else (bif Nat.ble i 6020 then .alpha [0, 1] [1, 8, 10, 12, 14, 16, 18]
 else .alpha [0, 1] [1, 8, 11, 14, 15, 16, 18])))
 else (bif Nat.ble i 6024 then (bif Nat.ble i 6022 then .alpha [0, 1] [1, 9, 10, 12, 13, 16, 18]
 else (bif Nat.ble i 6023 then .alpha [0, 1] [1, 9, 11, 12, 14, 15, 18]
 else .alpha [0, 1] [2, 3, 8, 12, 13, 17, 18]))
 else (bif Nat.ble i 6025 then .alpha [0, 1] [2, 3, 10, 13, 14, 16, 17]
 else (bif Nat.ble i 6026 then .alpha [0, 1] [2, 4, 8, 11, 14, 15, 16]
 else .alpha [0, 1] [2, 4, 8, 11, 14, 15, 17]))))
 else (bif Nat.ble i 6033 then (bif Nat.ble i 6030 then (bif Nat.ble i 6028 then .alpha [0, 1] [2, 4, 8, 12, 14, 15, 17]
 else (bif Nat.ble i 6029 then .alpha [0, 1] [2, 4, 8, 12, 14, 15, 18]
 else .alpha [0, 1] [2, 4, 8, 13, 14, 15, 17]))
 else (bif Nat.ble i 6031 then .alpha [0, 1] [2, 4, 8, 13, 14, 15, 18]
 else (bif Nat.ble i 6032 then .alpha [0, 1] [2, 4, 8, 13, 14, 17, 18]
 else .alpha [0, 1] [2, 4, 9, 13, 14, 16, 18])))
 else (bif Nat.ble i 6036 then (bif Nat.ble i 6034 then .alpha [0, 1] [2, 4, 9, 13, 14, 17, 18]
 else (bif Nat.ble i 6035 then .alpha [0, 1] [2, 4, 10, 11, 13, 15, 17]
 else .alpha [0, 1] [2, 4, 10, 12, 13, 15, 18]))
 else (bif Nat.ble i 6037 then .alpha [0, 1] [2, 4, 10, 13, 14, 17, 18]
 else (bif Nat.ble i 6038 then .alpha [0, 1] [2, 5, 10, 11, 12, 15, 18]
 else .alpha [0, 1] [2, 6, 7, 13, 14, 17, 18])))))
 else (bif Nat.ble i 6051 then (bif Nat.ble i 6045 then (bif Nat.ble i 6042 then (bif Nat.ble i 6040 then .alpha [0, 1] [2, 6, 8, 13, 14, 15, 18]
 else (bif Nat.ble i 6041 then .alpha [0, 1] [2, 6, 9, 13, 14, 16, 17]
 else .alpha [0, 1] [2, 6, 9, 13, 14, 17, 18]))
 else (bif Nat.ble i 6043 then .alpha [0, 1] [2, 6, 10, 12, 13, 17, 18]
 else (bif Nat.ble i 6044 then .alpha [0, 1] [2, 6, 10, 13, 14, 15, 16]
 else .alpha [0, 1] [2, 6, 10, 13, 14, 15, 17])))
 else (bif Nat.ble i 6048 then (bif Nat.ble i 6046 then .alpha [0, 1] [2, 7, 9, 11, 12, 15, 18]
 else (bif Nat.ble i 6047 then .alpha [0, 1] [2, 7, 9, 12, 14, 17, 18]
 else .alpha [0, 1] [2, 7, 10, 12, 13, 17, 18]))
 else (bif Nat.ble i 6049 then .alpha [0, 1] [2, 7, 10, 13, 14, 16, 17]
 else (bif Nat.ble i 6050 then .alpha [0, 1] [2, 7, 10, 13, 14, 16, 18]
 else .alpha [0, 1] [2, 7, 10, 13, 14, 17, 18]))))
 else (bif Nat.ble i 6057 then (bif Nat.ble i 6054 then (bif Nat.ble i 6052 then .alpha [0, 1] [2, 7, 11, 13, 14, 16, 18]
 else (bif Nat.ble i 6053 then .alpha [0, 1] [2, 8, 9, 12, 13, 17, 18]
 else .alpha [0, 1] [2, 8, 9, 13, 14, 17, 18]))
 else (bif Nat.ble i 6055 then .alpha [0, 1] [2, 8, 11, 12, 14, 15, 18]
 else (bif Nat.ble i 6056 then .alpha [0, 1] [2, 8, 11, 13, 14, 15, 17]
 else .alpha [0, 1] [2, 8, 11, 13, 14, 15, 18])))
 else (bif Nat.ble i 6060 then (bif Nat.ble i 6058 then .alpha [0, 1] [2, 8, 11, 13, 14, 16, 17]
 else (bif Nat.ble i 6059 then .alpha [0, 1] [2, 8, 11, 13, 14, 16, 18]
 else .alpha [0, 1] [2, 8, 11, 13, 14, 17, 18]))
 else (bif Nat.ble i 6061 then .alpha [0, 1] [2, 8, 11, 13, 15, 17, 18]
 else (bif Nat.ble i 6062 then .alpha [0, 1] [2, 8, 11, 13, 16, 17, 18]
 else .alpha [0, 1] [2, 8, 11, 14, 15, 16, 18]))))))

private def why1968 (i : Nat) : Reason :=
 (bif Nat.ble i 6087 then (bif Nat.ble i 6075 then (bif Nat.ble i 6069 then (bif Nat.ble i 6066 then (bif Nat.ble i 6064 then .alpha [0, 1] [2, 8, 11, 14, 15, 17, 18]
 else (bif Nat.ble i 6065 then .alpha [0, 1] [3, 4, 5, 13, 14, 17, 18]
 else .alpha [0, 1] [3, 4, 6, 11, 14, 16, 18]))
 else (bif Nat.ble i 6067 then .alpha [0, 1] [3, 4, 6, 12, 14, 15, 18]
 else (bif Nat.ble i 6068 then .alpha [0, 1] [3, 4, 8, 13, 14, 16, 18]
 else .alpha [0, 1] [3, 4, 8, 13, 14, 17, 18])))
 else (bif Nat.ble i 6072 then (bif Nat.ble i 6070 then .alpha [0, 1] [3, 4, 9, 13, 14, 17, 18]
 else (bif Nat.ble i 6071 then .alpha [0, 1] [3, 5, 9, 12, 14, 16, 18]
 else .alpha [0, 1] [3, 5, 9, 13, 14, 16, 18]))
 else (bif Nat.ble i 6073 then .alpha [0, 1] [3, 5, 9, 13, 14, 17, 18]
 else (bif Nat.ble i 6074 then .alpha [0, 1] [3, 5, 10, 11, 12, 17, 18]
 else .alpha [0, 1] [3, 5, 10, 11, 13, 16, 18]))))
 else (bif Nat.ble i 6081 then (bif Nat.ble i 6078 then (bif Nat.ble i 6076 then .alpha [0, 1] [3, 5, 10, 11, 14, 16, 17]
 else (bif Nat.ble i 6077 then .alpha [0, 1] [3, 6, 7, 13, 14, 17, 18]
 else .alpha [0, 1] [3, 6, 9, 13, 14, 16, 17]))
 else (bif Nat.ble i 6079 then .alpha [0, 1] [3, 6, 9, 13, 14, 17, 18]
 else (bif Nat.ble i 6080 then .alpha [0, 1] [3, 6, 10, 11, 14, 16, 18]
 else .alpha [0, 1] [3, 6, 10, 12, 13, 16, 17])))
 else (bif Nat.ble i 6084 then (bif Nat.ble i 6082 then .alpha [0, 1] [3, 6, 10, 12, 14, 15, 18]
 else (bif Nat.ble i 6083 then .alpha [0, 1] [3, 7, 8, 13, 14, 17, 18]
 else .alpha [0, 1] [3, 7, 12, 14, 15, 17, 18]))
 else (bif Nat.ble i 6085 then .alpha [0, 1] [3, 8, 10, 11, 13, 16, 17]
 else (bif Nat.ble i 6086 then .alpha [0, 1] [3, 8, 12, 13, 14, 16, 17]
 else .alpha [0, 1] [3, 8, 12, 13, 14, 16, 18])))))
 else (bif Nat.ble i 6099 then (bif Nat.ble i 6093 then (bif Nat.ble i 6090 then (bif Nat.ble i 6088 then .alpha [0, 1] [3, 8, 12, 13, 14, 17, 18]
 else (bif Nat.ble i 6089 then .alpha [0, 1] [3, 9, 10, 11, 14, 16, 18]
 else .alpha [0, 1] [3, 9, 10, 12, 14, 15, 18]))
 else (bif Nat.ble i 6091 then .alpha [0, 1] [3, 9, 11, 13, 14, 16, 18]
 else (bif Nat.ble i 6092 then .alpha [0, 1] [3, 9, 12, 13, 14, 16, 17]
 else .alpha [0, 1] [3, 9, 12, 13, 14, 16, 18])))
 else (bif Nat.ble i 6096 then (bif Nat.ble i 6094 then .alpha [0, 1] [3, 9, 12, 13, 14, 17, 18]
 else (bif Nat.ble i 6095 then .alpha [0, 1] [3, 9, 12, 14, 16, 17, 18]
 else .alpha [0, 1] [4, 5, 6, 12, 13, 17, 18]))
 else (bif Nat.ble i 6097 then .alpha [0, 1] [4, 5, 6, 13, 14, 17, 18]
 else (bif Nat.ble i 6098 then .alpha [0, 1] [4, 5, 7, 12, 13, 17, 18]
 else .alpha [0, 1] [4, 5, 9, 12, 13, 17, 18]))))
 else (bif Nat.ble i 6105 then (bif Nat.ble i 6102 then (bif Nat.ble i 6100 then .alpha [0, 1] [4, 5, 10, 12, 13, 17, 18]
 else (bif Nat.ble i 6101 then .alpha [0, 1] [4, 5, 10, 12, 14, 16, 17]
 else .alpha [0, 1] [4, 5, 12, 13, 14, 17, 18]))
 else (bif Nat.ble i 6103 then .alpha [0, 1] [4, 5, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 6104 then .alpha [0, 1] [4, 6, 7, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 6, 8, 11, 14, 16, 18])))
 else (bif Nat.ble i 6108 then (bif Nat.ble i 6106 then .alpha [0, 1] [4, 6, 8, 12, 13, 17, 18]
 else (bif Nat.ble i 6107 then .alpha [0, 1] [4, 6, 8, 12, 14, 15, 18]
 else .alpha [0, 1] [4, 6, 8, 12, 14, 16, 17]))
 else (bif Nat.ble i 6109 then .alpha [0, 1] [4, 6, 8, 13, 14, 17, 18]
 else (bif Nat.ble i 6110 then .alpha [0, 1] [4, 6, 9, 11, 14, 16, 18]
 else .alpha [0, 1] [4, 6, 9, 12, 14, 15, 18]))))))

private def why2016 (i : Nat) : Reason :=
 (bif Nat.ble i 6127 then (bif Nat.ble i 6119 then (bif Nat.ble i 6115 then (bif Nat.ble i 6113 then (bif Nat.ble i 6112 then .alpha [0, 1] [4, 6, 9, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 6, 10, 12, 13, 16, 17])
 else (bif Nat.ble i 6114 then .alpha [0, 1] [4, 6, 10, 12, 13, 17, 18]
 else .alpha [0, 1] [4, 6, 10, 13, 14, 16, 18]))
 else (bif Nat.ble i 6117 then (bif Nat.ble i 6116 then .alpha [0, 1] [4, 7, 8, 11, 13, 16, 18]
 else .alpha [0, 1] [4, 7, 8, 13, 14, 16, 18])
 else (bif Nat.ble i 6118 then .alpha [0, 1] [4, 7, 10, 12, 13, 17, 18]
 else .alpha [0, 1] [4, 7, 10, 13, 14, 16, 18])))
 else (bif Nat.ble i 6123 then (bif Nat.ble i 6121 then (bif Nat.ble i 6120 then .alpha [0, 1] [4, 7, 10, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 8, 9, 13, 14, 16, 17])
 else (bif Nat.ble i 6122 then .alpha [0, 1] [4, 8, 9, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 8, 10, 11, 13, 17, 18]))
 else (bif Nat.ble i 6125 then (bif Nat.ble i 6124 then .alpha [0, 1] [4, 8, 10, 12, 13, 16, 17]
 else .alpha [0, 1] [4, 8, 10, 12, 13, 16, 18])
 else (bif Nat.ble i 6126 then .alpha [0, 1] [4, 8, 10, 12, 13, 17, 18]
 else .alpha [0, 1] [4, 8, 10, 12, 14, 16, 18]))))
 else (bif Nat.ble i 6135 then (bif Nat.ble i 6131 then (bif Nat.ble i 6129 then (bif Nat.ble i 6128 then .alpha [0, 1] [4, 8, 10, 13, 14, 16, 18]
 else .alpha [0, 1] [4, 9, 10, 12, 14, 16, 18])
 else (bif Nat.ble i 6130 then .alpha [0, 1] [4, 9, 10, 12, 14, 17, 18]
 else .alpha [0, 1] [4, 9, 10, 13, 14, 16, 18]))
 else (bif Nat.ble i 6133 then (bif Nat.ble i 6132 then .alpha [0, 1] [4, 9, 11, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 9, 12, 13, 14, 16, 18])
 else (bif Nat.ble i 6134 then .alpha [0, 1] [4, 9, 12, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 9, 13, 14, 16, 17, 18])))
 else (bif Nat.ble i 6139 then (bif Nat.ble i 6137 then (bif Nat.ble i 6136 then .alpha [0, 1] [4, 10, 12, 13, 14, 17, 18]
 else .alpha [0, 1] [4, 10, 13, 14, 16, 17, 18])
 else (bif Nat.ble i 6138 then .alpha [0, 1] [5, 6, 7, 13, 14, 17, 18]
 else .alpha [0, 1] [5, 6, 8, 12, 13, 16, 18]))
 else (bif Nat.ble i 6141 then (bif Nat.ble i 6140 then .alpha [0, 1] [5, 6, 8, 13, 14, 16, 17]
 else .alpha [0, 1] [5, 6, 9, 12, 14, 17, 18])
 else (bif Nat.ble i 6142 then .alpha [0, 1] [5, 6, 9, 13, 14, 16, 18]
 else .alpha [0, 1] [5, 6, 9, 13, 14, 17, 18])))))

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 5103 then (bif Nat.ble i 4575 then (bif Nat.ble i 4335 then (bif Nat.ble i 4191 then (bif Nat.ble i 4143 then why0 i
 else why48 i)
 else (bif Nat.ble i 4239 then why96 i
 else (bif Nat.ble i 4287 then why144 i
 else why192 i)))
 else (bif Nat.ble i 4431 then (bif Nat.ble i 4383 then why240 i
 else why288 i)
 else (bif Nat.ble i 4479 then why336 i
 else (bif Nat.ble i 4527 then why384 i
 else why432 i))))
 else (bif Nat.ble i 4815 then (bif Nat.ble i 4671 then (bif Nat.ble i 4623 then why480 i
 else why528 i)
 else (bif Nat.ble i 4719 then why576 i
 else (bif Nat.ble i 4767 then why624 i
 else why672 i)))
 else (bif Nat.ble i 4959 then (bif Nat.ble i 4863 then why720 i
 else (bif Nat.ble i 4911 then why768 i
 else why816 i))
 else (bif Nat.ble i 5007 then why864 i
 else (bif Nat.ble i 5055 then why912 i
 else why960 i)))))
 else (bif Nat.ble i 5631 then (bif Nat.ble i 5343 then (bif Nat.ble i 5199 then (bif Nat.ble i 5151 then why1008 i
 else why1056 i)
 else (bif Nat.ble i 5247 then why1104 i
 else (bif Nat.ble i 5295 then why1152 i
 else why1200 i)))
 else (bif Nat.ble i 5487 then (bif Nat.ble i 5391 then why1248 i
 else (bif Nat.ble i 5439 then why1296 i
 else why1344 i))
 else (bif Nat.ble i 5535 then why1392 i
 else (bif Nat.ble i 5583 then why1440 i
 else why1488 i))))
 else (bif Nat.ble i 5871 then (bif Nat.ble i 5727 then (bif Nat.ble i 5679 then why1536 i
 else why1584 i)
 else (bif Nat.ble i 5775 then why1632 i
 else (bif Nat.ble i 5823 then why1680 i
 else why1728 i)))
 else (bif Nat.ble i 6015 then (bif Nat.ble i 5919 then why1776 i
 else (bif Nat.ble i 5967 then why1824 i
 else why1872 i))
 else (bif Nat.ble i 6063 then why1920 i
 else (bif Nat.ble i 6111 then why1968 i
 else why2016 i))))))

private def step (i : Nat) : Bool := legal (fact i) (why i)
private theorem stepOk4096 : interval step 4096 4128 = true := by decide +kernel
private theorem stepOk4128 : interval step 4128 4160 = true := by decide +kernel
private theorem stepOk4160 : interval step 4160 4192 = true := by decide +kernel
private theorem stepOk4192 : interval step 4192 4224 = true := by decide +kernel
private theorem stepOk4224 : interval step 4224 4256 = true := by decide +kernel
private theorem stepOk4256 : interval step 4256 4288 = true := by decide +kernel
private theorem stepOk4288 : interval step 4288 4320 = true := by decide +kernel
private theorem stepOk4320 : interval step 4320 4352 = true := by decide +kernel
private theorem stepOk4352 : interval step 4352 4384 = true := by decide +kernel
private theorem stepOk4384 : interval step 4384 4416 = true := by decide +kernel
private theorem stepOk4416 : interval step 4416 4448 = true := by decide +kernel
private theorem stepOk4448 : interval step 4448 4480 = true := by decide +kernel
private theorem stepOk4480 : interval step 4480 4512 = true := by decide +kernel
private theorem stepOk4512 : interval step 4512 4544 = true := by decide +kernel
private theorem stepOk4544 : interval step 4544 4576 = true := by decide +kernel
private theorem stepOk4576 : interval step 4576 4608 = true := by decide +kernel
private theorem stepOk4608 : interval step 4608 4640 = true := by decide +kernel
private theorem stepOk4640 : interval step 4640 4672 = true := by decide +kernel
private theorem stepOk4672 : interval step 4672 4704 = true := by decide +kernel
private theorem stepOk4704 : interval step 4704 4736 = true := by decide +kernel
private theorem stepOk4736 : interval step 4736 4768 = true := by decide +kernel
private theorem stepOk4768 : interval step 4768 4800 = true := by decide +kernel
private theorem stepOk4800 : interval step 4800 4832 = true := by decide +kernel
private theorem stepOk4832 : interval step 4832 4864 = true := by decide +kernel
private theorem stepOk4864 : interval step 4864 4896 = true := by decide +kernel
private theorem stepOk4896 : interval step 4896 4928 = true := by decide +kernel
private theorem stepOk4928 : interval step 4928 4960 = true := by decide +kernel
private theorem stepOk4960 : interval step 4960 4992 = true := by decide +kernel
private theorem stepOk4992 : interval step 4992 5024 = true := by decide +kernel
private theorem stepOk5024 : interval step 5024 5056 = true := by decide +kernel
private theorem stepOk5056 : interval step 5056 5088 = true := by decide +kernel
private theorem stepOk5088 : interval step 5088 5120 = true := by decide +kernel
private theorem stepOk5120 : interval step 5120 5152 = true := by decide +kernel
private theorem stepOk5152 : interval step 5152 5184 = true := by decide +kernel
private theorem stepOk5184 : interval step 5184 5216 = true := by decide +kernel
private theorem stepOk5216 : interval step 5216 5248 = true := by decide +kernel
private theorem stepOk5248 : interval step 5248 5280 = true := by decide +kernel
private theorem stepOk5280 : interval step 5280 5312 = true := by decide +kernel
private theorem stepOk5312 : interval step 5312 5344 = true := by decide +kernel
private theorem stepOk5344 : interval step 5344 5376 = true := by decide +kernel
private theorem stepOk5376 : interval step 5376 5408 = true := by decide +kernel
private theorem stepOk5408 : interval step 5408 5440 = true := by decide +kernel
private theorem stepOk5440 : interval step 5440 5472 = true := by decide +kernel
private theorem stepOk5472 : interval step 5472 5504 = true := by decide +kernel
private theorem stepOk5504 : interval step 5504 5536 = true := by decide +kernel
private theorem stepOk5536 : interval step 5536 5568 = true := by decide +kernel
private theorem stepOk5568 : interval step 5568 5600 = true := by decide +kernel
private theorem stepOk5600 : interval step 5600 5632 = true := by decide +kernel
private theorem stepOk5632 : interval step 5632 5664 = true := by decide +kernel
private theorem stepOk5664 : interval step 5664 5696 = true := by decide +kernel
private theorem stepOk5696 : interval step 5696 5728 = true := by decide +kernel
private theorem stepOk5728 : interval step 5728 5760 = true := by decide +kernel
private theorem stepOk5760 : interval step 5760 5792 = true := by decide +kernel
private theorem stepOk5792 : interval step 5792 5824 = true := by decide +kernel
private theorem stepOk5824 : interval step 5824 5856 = true := by decide +kernel
private theorem stepOk5856 : interval step 5856 5888 = true := by decide +kernel
private theorem stepOk5888 : interval step 5888 5920 = true := by decide +kernel
private theorem stepOk5920 : interval step 5920 5952 = true := by decide +kernel
private theorem stepOk5952 : interval step 5952 5984 = true := by decide +kernel
private theorem stepOk5984 : interval step 5984 6016 = true := by decide +kernel
private theorem stepOk6016 : interval step 6016 6048 = true := by decide +kernel
private theorem stepOk6048 : interval step 6048 6080 = true := by decide +kernel
private theorem stepOk6080 : interval step 6080 6112 = true := by decide +kernel
private theorem stepOk6112 : interval step 6112 6144 = true := by decide +kernel
private theorem stepAll : interval step 4096 6144 = true :=
  (intervals (intervals (intervals (intervals (intervals (intervals stepOk4096 stepOk4128) (intervals stepOk4160 stepOk4192)) (intervals (intervals stepOk4224 stepOk4256) (intervals stepOk4288 stepOk4320))) (intervals (intervals (intervals stepOk4352 stepOk4384) (intervals stepOk4416 stepOk4448)) (intervals (intervals stepOk4480 stepOk4512) (intervals stepOk4544 stepOk4576)))) (intervals (intervals (intervals (intervals stepOk4608 stepOk4640) (intervals stepOk4672 stepOk4704)) (intervals (intervals stepOk4736 stepOk4768) (intervals stepOk4800 stepOk4832))) (intervals (intervals (intervals stepOk4864 stepOk4896) (intervals stepOk4928 stepOk4960)) (intervals (intervals stepOk4992 stepOk5024) (intervals stepOk5056 stepOk5088))))) (intervals (intervals (intervals (intervals (intervals stepOk5120 stepOk5152) (intervals stepOk5184 stepOk5216)) (intervals (intervals stepOk5248 stepOk5280) (intervals stepOk5312 stepOk5344))) (intervals (intervals (intervals stepOk5376 stepOk5408) (intervals stepOk5440 stepOk5472)) (intervals (intervals stepOk5504 stepOk5536) (intervals stepOk5568 stepOk5600)))) (intervals (intervals (intervals (intervals stepOk5632 stepOk5664) (intervals stepOk5696 stepOk5728)) (intervals (intervals stepOk5760 stepOk5792) (intervals stepOk5824 stepOk5856))) (intervals (intervals (intervals stepOk5888 stepOk5920) (intervals stepOk5952 stepOk5984)) (intervals (intervals stepOk6016 stepOk6048) (intervals stepOk6080 stepOk6112))))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 4096 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 6144 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 4096
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Pair.Data.Input2
