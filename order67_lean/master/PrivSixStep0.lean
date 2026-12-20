import order67_lean.master.PrivSixData

/-! RUP derivation of clauses 6961 to 9008. -/
namespace Erdos151.Order67.Master.Priv.Six.Data.Step0
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def hints0 (i : Nat) : Nat :=
 (bif Nat.ble i 6984 then (bif Nat.ble i 6972 then (bif Nat.ble i 6966 then (bif Nat.ble i 6963 then (bif Nat.ble i 6961 then 0x61500035b90046b8e028d704031a6681234cb0206992038d28406
 else (bif Nat.ble i 6962 then 0x6b5c000d19c07
 else 0x64c00034f31386a022d8d42469))
 else (bif Nat.ble i 6964 then 0x1994000d42c88
 else (bif Nat.ble i 6965 then 0x6a3c000d9a099
 else 0x6cd4000d4acab)))
 else (bif Nat.ble i 6969 then (bif Nat.ble i 6967 then 0x5c0006ccc3c0d9b0be
 else (bif Nat.ble i 6968 then 0x2f1e0006ccc3c0d9b0be
 else 0xcb60006a1a448d4849a))
 else (bif Nat.ble i 6970 then 0x3c0000309808061200a0c280246b76010d70c04
 else (bif Nat.ble i 6971 then 0x69a8000c69c15
 else 0xd540006ae2968d61546))))
 else (bif Nat.ble i 6978 then (bif Nat.ble i 6975 then (bif Nat.ble i 6973 then 0x63600034e109069d6168d3c437
 else (bif Nat.ble i 6974 then 0x2bde0006cd85f0d9e842
 else 0x2b940006ccc3c0d9e842))
 else (bif Nat.ble i 6976 then 0x4a0006cd85f0d9e842
 else (bif Nat.ble i 6977 then 0x460006ccc3c0d9e842
 else 0x500000c5a00818c81c8d39426)))
 else (bif Nat.ble i 6981 then (bif Nat.ble i 6979 then 0x4f0000c2c00818700b8d34c0c
 else (bif Nat.ble i 6980 then 0x6a9000034b0e8
 else 0x32d00006bc8d10d7499d))
 else (bif Nat.ble i 6982 then 0x32ea0006c44d60d811a7
 else (bif Nat.ble i 6983 then 0x1908000d3dc50
 else 0x69c4000317825)))))
 else (bif Nat.ble i 6996 then (bif Nat.ble i 6990 then (bif Nat.ble i 6987 then (bif Nat.ble i 6985 then 0x6d20000d3b42e
 else (bif Nat.ble i 6986 then 0xd120006a8e738d57cfd
 else 0x6c00000c735a5))
 else (bif Nat.ble i 6988 then 0x6d08000d38c25
 else (bif Nat.ble i 6989 then 0x322e0006c04d30d789a1
 else 0x4c0000c240086b66020d6d008)))
 else (bif Nat.ble i 6993 then (bif Nat.ble i 6991 then 0x6b7c000078409
 else (bif Nat.ble i 6992 then 0x1b4b00036446bc6c38d50d801a5
 else 0x6bc0000da85a0))
 else (bif Nat.ble i 6994 then 0x31b00006ccc3c0da85a0
 else (bif Nat.ble i 6995 then 0x31b20006ccc3c0da85a0
 else 0x31b40006ccc3c0da85a0))))
 else (bif Nat.ble i 7002 then (bif Nat.ble i 6999 then (bif Nat.ble i 6997 then 0x6b9c000da8d9b
 else (bif Nat.ble i 6998 then 0x31aa0006cf4210da8d9b
 else 0x31ac0006cf4210da8d9b))
 else (bif Nat.ble i 7000 then 0x31ae0006cf4210da8d9b
 else (bif Nat.ble i 7001 then 0x6cec000daad96
 else 0x699c000dacc0f)))
 else (bif Nat.ble i 7005 then (bif Nat.ble i 7003 then 0x10000d99878
 else (bif Nat.ble i 7004 then 0x1c000d9e842
 else 0x20000d99878))
 else (bif Nat.ble i 7006 then 0x24000d9b0be
 else (bif Nat.ble i 7007 then 0x3c000d9e842
 else 0x40000d99878))))))

private def hints48 (i : Nat) : Nat :=
 (bif Nat.ble i 7032 then (bif Nat.ble i 7020 then (bif Nat.ble i 7014 then (bif Nat.ble i 7011 then (bif Nat.ble i 7009 then 0x44000d9b0be
 else (bif Nat.ble i 7010 then 0x64000d9e842
 else 0x68000d99878))
 else (bif Nat.ble i 7012 then 0x70000d9b0be
 else (bif Nat.ble i 7013 then 0x90000d9e842
 else 0x98000d9e842)))
 else (bif Nat.ble i 7017 then (bif Nat.ble i 7015 then 0x9c000d9e842
 else (bif Nat.ble i 7016 then 0xa0000d9e842
 else 0xa4000d9e842))
 else (bif Nat.ble i 7018 then 0xa8000d9e842
 else (bif Nat.ble i 7019 then 0xac000d9e842
 else 0xb0000d9e842))))
 else (bif Nat.ble i 7026 then (bif Nat.ble i 7023 then (bif Nat.ble i 7021 then 0xb4000d99878
 else (bif Nat.ble i 7022 then 0xbc000d99878
 else 0xc0000d99878))
 else (bif Nat.ble i 7024 then 0xc4000d99878
 else (bif Nat.ble i 7025 then 0xc8000d99878
 else 0xcc000d99878)))
 else (bif Nat.ble i 7029 then (bif Nat.ble i 7027 then 0xd0000d99878
 else (bif Nat.ble i 7028 then 0xd4000d99878
 else 0xf0000d9b0be))
 else (bif Nat.ble i 7030 then 0xf4000d9b0be
 else (bif Nat.ble i 7031 then 0xf8000d9b0be
 else 0xfc000d9b0be)))))
 else (bif Nat.ble i 7044 then (bif Nat.ble i 7038 then (bif Nat.ble i 7035 then (bif Nat.ble i 7033 then 0x100000d9b0be
 else (bif Nat.ble i 7034 then 0x104000d9b0be
 else 0x185c000dad40a))
 else (bif Nat.ble i 7036 then 0xc300006d66078dad40a
 else (bif Nat.ble i 7037 then 0x1864000dacc0f
 else 0xc340006d66078dad40a)))
 else (bif Nat.ble i 7041 then (bif Nat.ble i 7039 then 0x186c000dad40a
 else (bif Nat.ble i 7040 then 0xc380006d66078dad40a
 else 0x1874000dacc0f))
 else (bif Nat.ble i 7042 then 0x1878000dacc0f
 else (bif Nat.ble i 7043 then 0xc3e0006d66078dad40a
 else 0xc400006d66078dad40a))))
 else (bif Nat.ble i 7050 then (bif Nat.ble i 7047 then (bif Nat.ble i 7045 then 0xc420006d6a050dacc0f
 else (bif Nat.ble i 7046 then 0xc5c0006d5e168dab424
 else 0xc600006d621b8dab424))
 else (bif Nat.ble i 7048 then 0xc620006d621b8dabc2d
 else (bif Nat.ble i 7049 then 0x63200036b10dc6d5e168dab424
 else 0xc660006d621b8dabc2d)))
 else (bif Nat.ble i 7053 then (bif Nat.ble i 7051 then 0x63400036b10dc6d5e168dab424
 else (bif Nat.ble i 7052 then 0x63500036ad0906d5e168dac437
 else 0xc860006d4e2d8da944e))
 else (bif Nat.ble i 7054 then 0x64400036a91a46d4e2d8da944e
 else (bif Nat.ble i 7055 then 0xc8a0006d52348da944e
 else 0xc8c0006d52348da9c5b))))))

private def hints96 (i : Nat) : Nat :=
 (bif Nat.ble i 7080 then (bif Nat.ble i 7068 then (bif Nat.ble i 7062 then (bif Nat.ble i 7059 then (bif Nat.ble i 7057 then 0x64700036a91a46d4e2d8da944e
 else (bif Nat.ble i 7058 then 0xc900006d52348da944e
 else 0xc920006d52348da9c5b))
 else (bif Nat.ble i 7060 then 0x64a00036a91a46d4e2d8da944e
 else (bif Nat.ble i 7061 then 0x64b00036a51386d4e2d8daa469
 else 0x3660001b5785a36ad0906d66078dad40a)))
 else (bif Nat.ble i 7065 then (bif Nat.ble i 7063 then 0x6cd00036af0b46d5a120dad40a
 else (bif Nat.ble i 7064 then 0x6ce00036b10dc6d5a120dad40a
 else 0x6cf00036b10dc6d5a120dacc0f))
 else (bif Nat.ble i 7066 then 0x6d000036b10dc6d5e168dacc0f
 else (bif Nat.ble i 7067 then 0x6d100036b10dc6d5e168dad40a
 else 0x6d200036b10dc6d5e168dacc0f))))
 else (bif Nat.ble i 7074 then (bif Nat.ble i 7071 then (bif Nat.ble i 7069 then 0x3698001b5886e36ad0906d66078dad40a
 else (bif Nat.ble i 7070 then 0x36a0001b5886e36af0b46d66078dad40a
 else 0x36a8001b5886e36af0b46d5a120dad40a))
 else (bif Nat.ble i 7072 then 0x36b0001b5886e36af0b46d5a120dacc0f
 else (bif Nat.ble i 7073 then 0x3888001b538b636a51386d66078dad40a
 else 0x71200036a716c6d4a270dad40a)))
 else (bif Nat.ble i 7077 then (bif Nat.ble i 7075 then 0x71300036a91a46d4a270dad40a
 else (bif Nat.ble i 7076 then 0x71400036a91a46d4e2d8dad40a
 else 0x71500036a91a46d4a270dacc0f))
 else (bif Nat.ble i 7078 then 0x71600036a91a46d4e2d8dacc0f
 else (bif Nat.ble i 7079 then 0x71700036a91a46d4e2d8dad40a
 else 0x71800036a91a46d4a270dacc0f)))))
 else (bif Nat.ble i 7092 then (bif Nat.ble i 7086 then (bif Nat.ble i 7083 then (bif Nat.ble i 7081 then 0x71900036a91a46d4e2d8dacc0f
 else (bif Nat.ble i 7082 then 0x38d0001b538b636a51386d66078dad40a
 else 0x38d8001b548d236a51386d66078dad40a))
 else (bif Nat.ble i 7084 then 0x38e0001b548d236a716c6d66078dad40a
 else (bif Nat.ble i 7085 then 0x1c74000daa4691b538b636a51386d66078dad40a
 else 0x38f0001b548d236a716c6d4a270dad40a)))
 else (bif Nat.ble i 7089 then (bif Nat.ble i 7087 then 0x38f8001b548d236a716c6d4a270dacc0f
 else (bif Nat.ble i 7088 then 0xecc0006d66078dad40a
 else 0x1d9c000dad40a))
 else (bif Nat.ble i 7090 then 0x1da0000dad40a
 else (bif Nat.ble i 7091 then 0x1da4000dad40a
 else 0x1da8000dacc0f))))
 else (bif Nat.ble i 7098 then (bif Nat.ble i 7095 then (bif Nat.ble i 7093 then 0x1dac000dacc0f
 else (bif Nat.ble i 7094 then 0x1db0000dacc0f
 else 0x1db4000dad40a))
 else (bif Nat.ble i 7096 then 0x1db8000dacc0f
 else (bif Nat.ble i 7097 then 0x1dbc000dacc0f
 else 0xee00006d66078dad40a)))
 else (bif Nat.ble i 7101 then (bif Nat.ble i 7099 then 0xee20006d6a050dacc0f
 else (bif Nat.ble i 7100 then 0xee40006d66078dad40a
 else 0xee60006d6a050dacc0f))
 else (bif Nat.ble i 7102 then 0x1dd0000dad40a
 else (bif Nat.ble i 7103 then 0x1dd4000dacc0f
 else 0xfb20006d66078dad40a))))))

private def hints144 (i : Nat) : Nat :=
 (bif Nat.ble i 7128 then (bif Nat.ble i 7116 then (bif Nat.ble i 7110 then (bif Nat.ble i 7107 then (bif Nat.ble i 7105 then 0x1f68000dad40a
 else (bif Nat.ble i 7106 then 0x1f6c000dad40a
 else 0x1f70000dad40a))
 else (bif Nat.ble i 7108 then 0x1f74000dacc0f
 else (bif Nat.ble i 7109 then 0x1f78000dacc0f
 else 0x1f7c000dacc0f)))
 else (bif Nat.ble i 7113 then (bif Nat.ble i 7111 then 0x1f80000dad40a
 else (bif Nat.ble i 7112 then 0x1f84000dacc0f
 else 0xfc40006d6a050dacc0f))
 else (bif Nat.ble i 7114 then 0xfc60006d6a050dacc0f
 else (bif Nat.ble i 7115 then 0x1f90000dad40a
 else 0x10720006d66078dad40a))))
 else (bif Nat.ble i 7122 then (bif Nat.ble i 7119 then (bif Nat.ble i 7117 then 0x20e8000dad40a
 else (bif Nat.ble i 7118 then 0x20ec000dad40a
 else 0x20f0000dad40a))
 else (bif Nat.ble i 7120 then 0x20f4000dacc0f
 else (bif Nat.ble i 7121 then 0x20f8000dad40a
 else 0x20fc000dacc0f)))
 else (bif Nat.ble i 7125 then (bif Nat.ble i 7123 then 0x10800006d66078dad40a
 else (bif Nat.ble i 7124 then 0x10820006d66078dad40a
 else 0x10840006d6a050dacc0f))
 else (bif Nat.ble i 7126 then 0x10860006d6a050dacc0f
 else (bif Nat.ble i 7127 then 0x2110000dacc0f
 else 0x4440001b538b636a51386d5e168dab424)))))
 else (bif Nat.ble i 7140 then (bif Nat.ble i 7134 then (bif Nat.ble i 7131 then (bif Nat.ble i 7129 then 0x4448001b548d236a51386d5e168dab424
 else (bif Nat.ble i 7130 then 0x4450001b538b636a51386d621b8dab424
 else 0x4458001b548d236a51386d621b8dab424))
 else (bif Nat.ble i 7132 then 0x4460001b548d236a716c6d621b8dab424
 else (bif Nat.ble i 7133 then 0x4468001b548d236a716c6d621b8dab424
 else 0x4470001b548d236a51386d621b8dabc2d)))
 else (bif Nat.ble i 7137 then (bif Nat.ble i 7135 then 0x4478001b548d236a716c6d621b8dabc2d
 else (bif Nat.ble i 7136 then 0x4480001b548d236a716c6d621b8dab424
 else 0x4488001b5289c36a91a46d621b8dabc2d))
 else (bif Nat.ble i 7138 then 0x4490001b548d236a716c6d621b8dabc2d
 else (bif Nat.ble i 7139 then 0x224c000dab4241b5289c36a716c6d621b8dabc2d
 else 0x2250000dab4241b5289c36a91a46d621b8dabc2d))))
 else (bif Nat.ble i 7146 then (bif Nat.ble i 7143 then (bif Nat.ble i 7141 then 0x2254000dac4371b538b636ad0906d5e168daa469
 else (bif Nat.ble i 7142 then 0x2258000da944e1b538b636a91a46d5e168dab424
 else 0x225c000da944e1b538b636a91a46d621b8dab424))
 else (bif Nat.ble i 7144 then 0x2260000daa4691b5886e36a716c6d5e168da944e
 else (bif Nat.ble i 7145 then 0x2264000da0c84
 else 0x2268000da0c84)))
 else (bif Nat.ble i 7149 then (bif Nat.ble i 7147 then 0x226c000da0c84
 else (bif Nat.ble i 7148 then 0x2270000da0c84
 else 0x2274000da0c84))
 else (bif Nat.ble i 7150 then 0x227c000da0c84
 else (bif Nat.ble i 7151 then 0x2280000da0c84
 else 0x2288000da0c84))))))

private def hints192 (i : Nat) : Nat :=
 (bif Nat.ble i 7176 then (bif Nat.ble i 7164 then (bif Nat.ble i 7158 then (bif Nat.ble i 7155 then (bif Nat.ble i 7153 then 0x228c000da0c84
 else (bif Nat.ble i 7154 then 0x2290000da0c84
 else 0x2294000da0c84))
 else (bif Nat.ble i 7156 then 0x2298000da0c84
 else (bif Nat.ble i 7157 then 0x229c000da0c84
 else 0x22a4000da0c84)))
 else (bif Nat.ble i 7161 then (bif Nat.ble i 7159 then 0x22a8000da0c84
 else (bif Nat.ble i 7160 then 0x22b0000da0c84
 else 0x22c8000da0c84))
 else (bif Nat.ble i 7162 then 0x22cc000da0c84
 else (bif Nat.ble i 7163 then 0x22d0000da0c84
 else 0x22d4000da0c84))))
 else (bif Nat.ble i 7170 then (bif Nat.ble i 7167 then (bif Nat.ble i 7165 then 0x22e0000da0c84
 else (bif Nat.ble i 7166 then 0x22e8000da0c84
 else 0x22ec000da0c84))
 else (bif Nat.ble i 7168 then 0x22f0000da0c84
 else (bif Nat.ble i 7169 then 0x22f8000da0c84
 else 0x22fc000da0c84)))
 else (bif Nat.ble i 7173 then (bif Nat.ble i 7171 then 0x2300000da0c84
 else (bif Nat.ble i 7172 then 0x2304000da0c84
 else 0x2308000da0c84))
 else (bif Nat.ble i 7174 then 0x230c000da0c84
 else (bif Nat.ble i 7175 then 0x231c000da0c84
 else 0x2320000da0c84)))))
 else (bif Nat.ble i 7188 then (bif Nat.ble i 7182 then (bif Nat.ble i 7179 then (bif Nat.ble i 7177 then 0x2328000da0c84
 else (bif Nat.ble i 7178 then 0x232c000da0c84
 else 0x2330000da0c84))
 else (bif Nat.ble i 7180 then 0x2338000da0c84
 else (bif Nat.ble i 7181 then 0x233c000da0c84
 else 0x2340000da0c84)))
 else (bif Nat.ble i 7185 then (bif Nat.ble i 7183 then 0x2348000da0c84
 else (bif Nat.ble i 7184 then 0x234c000da0c84
 else 0x2350000da0c84))
 else (bif Nat.ble i 7186 then 0x2358000da0c84
 else (bif Nat.ble i 7187 then 0x2360000da0c84
 else 0x2364000da0c84))))
 else (bif Nat.ble i 7194 then (bif Nat.ble i 7191 then (bif Nat.ble i 7189 then 0x2370000da0c84
 else (bif Nat.ble i 7190 then 0x2378000da0c84
 else 0x2384000da0c84))
 else (bif Nat.ble i 7192 then 0x2388000da0c84
 else (bif Nat.ble i 7193 then 0x238c000da0c84
 else 0x2390000da0c84)))
 else (bif Nat.ble i 7197 then (bif Nat.ble i 7195 then 0x2394000da0c84
 else (bif Nat.ble i 7196 then 0x2398000da0c84
 else 0x11ce0006d5e168dab424))
 else (bif Nat.ble i 7198 then 0x11d00006d5e168dab424
 else (bif Nat.ble i 7199 then 0x11d20006d621b8dab424
 else 0x11d40006d621b8dab424))))))

private def hints240 (i : Nat) : Nat :=
 (bif Nat.ble i 7224 then (bif Nat.ble i 7212 then (bif Nat.ble i 7206 then (bif Nat.ble i 7203 then (bif Nat.ble i 7201 then 0x11d60006d621b8dab424
 else (bif Nat.ble i 7202 then 0x11d80006d621b8dab424
 else 0x11da0006d621b8dabc2d))
 else (bif Nat.ble i 7204 then 0x11dc0006d621b8dabc2d
 else (bif Nat.ble i 7205 then 0x11de0006d621b8dabc2d
 else 0x11e00006d621b8dab424)))
 else (bif Nat.ble i 7209 then (bif Nat.ble i 7207 then 0x11e20006d621b8dab424
 else (bif Nat.ble i 7208 then 0x11e40006d621b8dabc2d
 else 0x11e60006d621b8dabc2d))
 else (bif Nat.ble i 7210 then 0x11e80006d621b8dabc2d
 else (bif Nat.ble i 7211 then 0x8f500036b10dc6d5e168dab424
 else 0x8f600036b10dc6d5a120dabc2d))))
 else (bif Nat.ble i 7218 then (bif Nat.ble i 7215 then (bif Nat.ble i 7213 then 0x8f700036b10dc6d5a120dabc2d
 else (bif Nat.ble i 7214 then 0x11f00006d5e168dab424
 else 0x11f20006d621b8dab424))
 else (bif Nat.ble i 7216 then 0x11f40006d621b8dabc2d
 else (bif Nat.ble i 7217 then 0x23f0000da04ca
 else 0x23f4000da04ca)))
 else (bif Nat.ble i 7221 then (bif Nat.ble i 7219 then 0x23fc000da04ca
 else (bif Nat.ble i 7220 then 0x2404000da04ca
 else 0x2408000da04ca))
 else (bif Nat.ble i 7222 then 0x2414000da04ca
 else (bif Nat.ble i 7223 then 0x241c000da04ca
 else 0x2420000da04ca)))))
 else (bif Nat.ble i 7236 then (bif Nat.ble i 7230 then (bif Nat.ble i 7227 then (bif Nat.ble i 7225 then 0x2428000da04ca
 else (bif Nat.ble i 7226 then 0x242c000da04ca
 else 0x2434000da04ca))
 else (bif Nat.ble i 7228 then 0x2438000da04ca
 else (bif Nat.ble i 7229 then 0x2440000da04ca
 else 0x2448000da04ca)))
 else (bif Nat.ble i 7233 then (bif Nat.ble i 7231 then 0x244c000da04ca
 else (bif Nat.ble i 7232 then 0x245c000da04ca
 else 0x2464000da04ca))
 else (bif Nat.ble i 7234 then 0x2468000da04ca
 else (bif Nat.ble i 7235 then 0x247c000da04ca
 else 0x2480000da04ca))))
 else (bif Nat.ble i 7242 then (bif Nat.ble i 7239 then (bif Nat.ble i 7237 then 0x2484000da04ca
 else (bif Nat.ble i 7238 then 0x248c000da04ca
 else 0x2494000da04ca))
 else (bif Nat.ble i 7240 then 0x2498000da04ca
 else (bif Nat.ble i 7241 then 0x24ac000da04ca
 else 0x24b4000da04ca)))
 else (bif Nat.ble i 7245 then (bif Nat.ble i 7243 then 0x24b8000da04ca
 else (bif Nat.ble i 7244 then 0x24bc000da04ca
 else 0x24c4000da04ca))
 else (bif Nat.ble i 7246 then 0x24d0000da04ca
 else (bif Nat.ble i 7247 then 0x24d8000da04ca
 else 0x24dc000da04ca))))))

private def hints288 (i : Nat) : Nat :=
 (bif Nat.ble i 7272 then (bif Nat.ble i 7260 then (bif Nat.ble i 7254 then (bif Nat.ble i 7251 then (bif Nat.ble i 7249 then 0x24e0000da04ca
 else (bif Nat.ble i 7250 then 0x24ec000da04ca
 else 0x24f4000da04ca))
 else (bif Nat.ble i 7252 then 0x24f8000da04ca
 else (bif Nat.ble i 7253 then 0x2504000da04ca
 else 0x2508000da04ca)))
 else (bif Nat.ble i 7257 then (bif Nat.ble i 7255 then 0x250c000da04ca
 else (bif Nat.ble i 7256 then 0x2510000da04ca
 else 0x2514000da04ca))
 else (bif Nat.ble i 7258 then 0x252c000da04ca
 else (bif Nat.ble i 7259 then 0x2530000da04ca
 else 0x253c000da04ca))))
 else (bif Nat.ble i 7266 then (bif Nat.ble i 7263 then (bif Nat.ble i 7261 then 0x2540000da04ca
 else (bif Nat.ble i 7262 then 0x2544000da04ca
 else 0x2550000da04ca))
 else (bif Nat.ble i 7264 then 0x2554000da04ca
 else (bif Nat.ble i 7265 then 0x255c000da04ca
 else 0x2564000da04ca)))
 else (bif Nat.ble i 7269 then (bif Nat.ble i 7267 then 0x2568000da04ca
 else (bif Nat.ble i 7268 then 0x2578000da04ca
 else 0x257c000da04ca))
 else (bif Nat.ble i 7270 then 0x2580000da04ca
 else (bif Nat.ble i 7271 then 0x2584000da04ca
 else 0x258c000da04ca)))))
 else (bif Nat.ble i 7284 then (bif Nat.ble i 7278 then (bif Nat.ble i 7275 then (bif Nat.ble i 7273 then 0x2590000da04ca
 else (bif Nat.ble i 7274 then 0x259c000da04ca
 else 0x25a0000da04ca))
 else (bif Nat.ble i 7276 then 0x25a4000da04ca
 else (bif Nat.ble i 7277 then 0x25ac000da04ca
 else 0x25b0000da04ca)))
 else (bif Nat.ble i 7281 then (bif Nat.ble i 7279 then 0x25c4000da04ca
 else (bif Nat.ble i 7280 then 0x25c8000da04ca
 else 0x25cc000da04ca))
 else (bif Nat.ble i 7282 then 0x25d0000da04ca
 else (bif Nat.ble i 7283 then 0x25d4000da04ca
 else 0x25d8000da04ca))))
 else (bif Nat.ble i 7290 then (bif Nat.ble i 7287 then (bif Nat.ble i 7285 then 0x25dc000da04ca
 else (bif Nat.ble i 7286 then 0x12f40006d5e168dab424
 else 0x12f60006d5e168dab424))
 else (bif Nat.ble i 7288 then 0x12f80006d621b8dab424
 else (bif Nat.ble i 7289 then 0x12fa0006d621b8dab424
 else 0x12fc0006d621b8dab424)))
 else (bif Nat.ble i 7293 then (bif Nat.ble i 7291 then 0x12fe0006d621b8dab424
 else (bif Nat.ble i 7292 then 0x13000006d621b8dabc2d
 else 0x13020006d621b8dabc2d))
 else (bif Nat.ble i 7294 then 0x13040006d621b8dabc2d
 else (bif Nat.ble i 7295 then 0x13060006d621b8dab424
 else 0x13080006d621b8dabc2d))))))

private def hints336 (i : Nat) : Nat :=
 (bif Nat.ble i 7320 then (bif Nat.ble i 7308 then (bif Nat.ble i 7302 then (bif Nat.ble i 7299 then (bif Nat.ble i 7297 then 0x98500036b10dc6d5e168dab424
 else (bif Nat.ble i 7298 then 0x130c0006d5a120dac437
 else 0x130e0006d621b8dabc2d))
 else (bif Nat.ble i 7300 then 0x13ea0006d5e168dab424
 else (bif Nat.ble i 7301 then 0x13ec0006d5e168dab424
 else 0x13ee0006d621b8dab424)))
 else (bif Nat.ble i 7305 then (bif Nat.ble i 7303 then 0x13f00006d621b8dab424
 else (bif Nat.ble i 7304 then 0x13f20006d621b8dab424
 else 0x13f40006d621b8dab424))
 else (bif Nat.ble i 7306 then 0x13f60006d621b8dabc2d
 else (bif Nat.ble i 7307 then 0x13f80006d621b8dab424
 else 0x13fa0006d621b8dabc2d))))
 else (bif Nat.ble i 7314 then (bif Nat.ble i 7311 then (bif Nat.ble i 7309 then 0x9fe00036b10dc6d5a120dabc2d
 else (bif Nat.ble i 7310 then 0x9ff00036ad0906d621b8dabc2d
 else 0xa0000036b10dc6d5e168dab424))
 else (bif Nat.ble i 7312 then 0x14020006d5e168dab424
 else (bif Nat.ble i 7313 then 0x14040006d5e168dac437
 else 0x14b60006d4e2d8da944e)))
 else (bif Nat.ble i 7317 then (bif Nat.ble i 7315 then 0x14b80006d4e2d8da944e
 else (bif Nat.ble i 7316 then 0x14ba0006d4e2d8da944e
 else 0x14bc0006d52348da944e))
 else (bif Nat.ble i 7318 then 0x14be0006d52348da944e
 else (bif Nat.ble i 7319 then 0x14c00006d52348da944e
 else 0x14c20006d52348da9c5b)))))
 else (bif Nat.ble i 7332 then (bif Nat.ble i 7326 then (bif Nat.ble i 7323 then (bif Nat.ble i 7321 then 0x14c40006d4e2d8da944e
 else (bif Nat.ble i 7322 then 0x14c60006d52348da944e
 else 0x14c80006d52348da944e))
 else (bif Nat.ble i 7324 then 0x14ca0006d52348da944e
 else (bif Nat.ble i 7325 then 0x14cc0006d52348da9c5b
 else 0x14ce0006d52348da9c5b)))
 else (bif Nat.ble i 7329 then (bif Nat.ble i 7327 then 0x14d00006d52348da9c5b
 else (bif Nat.ble i 7328 then 0x14d20006d52348da944e
 else 0x14d40006d52348da944e))
 else (bif Nat.ble i 7330 then 0x14d60006d52348da9c5b
 else (bif Nat.ble i 7331 then 0x14d80006d52348da9c5b
 else 0x14da0006d52348da9c5b))))
 else (bif Nat.ble i 7338 then (bif Nat.ble i 7335 then (bif Nat.ble i 7333 then 0xa6e00036a51386d52348da9c5b
 else (bif Nat.ble i 7334 then 0xa6f00036a716c6d4a270daa469
 else 0xa7000036a51386d52348da9c5b))
 else (bif Nat.ble i 7336 then 0x14e20006d4a270da9c5b
 else (bif Nat.ble i 7337 then 0x14e40006d4a270daa469
 else 0x14e60006d4e2d8daa469)))
 else (bif Nat.ble i 7341 then (bif Nat.ble i 7339 then 0x29d4000d9bcce
 else (bif Nat.ble i 7340 then 0x29d8000d9bcce
 else 0x29e4000d9bcce))
 else (bif Nat.ble i 7342 then 0x29ec000d9bcce
 else (bif Nat.ble i 7343 then 0x29f0000d9bcce
 else 0x29fc000d9bcce))))))

private def hints384 (i : Nat) : Nat :=
 (bif Nat.ble i 7368 then (bif Nat.ble i 7356 then (bif Nat.ble i 7350 then (bif Nat.ble i 7347 then (bif Nat.ble i 7345 then 0x2a04000d9bcce
 else (bif Nat.ble i 7346 then 0x2a08000d9bcce
 else 0x2a18000d9bcce))
 else (bif Nat.ble i 7348 then 0x2a1c000d9bcce
 else (bif Nat.ble i 7349 then 0x2a24000d9bcce
 else 0x2a28000d9bcce)))
 else (bif Nat.ble i 7353 then (bif Nat.ble i 7351 then 0x2a34000d9bcce
 else (bif Nat.ble i 7352 then 0x2a3c000d9bcce
 else 0x2a40000d9bcce))
 else (bif Nat.ble i 7354 then 0x2a50000d9bcce
 else (bif Nat.ble i 7355 then 0x2a58000d9bcce
 else 0x2a5c000d9bcce))))
 else (bif Nat.ble i 7362 then (bif Nat.ble i 7359 then (bif Nat.ble i 7357 then 0x2a6c000d9bcce
 else (bif Nat.ble i 7358 then 0x2a70000d9bcce
 else 0x2a74000d9bcce))
 else (bif Nat.ble i 7360 then 0x2a7c000d9bcce
 else (bif Nat.ble i 7361 then 0x2a9c000d9bcce
 else 0x2aa4000d9bcce)))
 else (bif Nat.ble i 7365 then (bif Nat.ble i 7363 then 0x2aa8000d9bcce
 else (bif Nat.ble i 7364 then 0x2ab0000d9bcce
 else 0x2ab8000d9bcce))
 else (bif Nat.ble i 7366 then 0x2abc000d9bcce
 else (bif Nat.ble i 7367 then 0x2ac8000d9bcce
 else 0x2ad0000d9bcce)))))
 else (bif Nat.ble i 7380 then (bif Nat.ble i 7374 then (bif Nat.ble i 7371 then (bif Nat.ble i 7369 then 0x2ad4000d9bcce
 else (bif Nat.ble i 7370 then 0x2adc000d9bcce
 else 0x2ae4000d9bcce))
 else (bif Nat.ble i 7372 then 0x2ae8000d9bcce
 else (bif Nat.ble i 7373 then 0x2af8000d9bcce
 else 0x2afc000d9bcce)))
 else (bif Nat.ble i 7377 then (bif Nat.ble i 7375 then 0x2b00000d9bcce
 else (bif Nat.ble i 7376 then 0x2b0c000d9bcce
 else 0x2b10000d9bcce))
 else (bif Nat.ble i 7378 then 0x2b14000d9bcce
 else (bif Nat.ble i 7379 then 0x2b1c000d9bcce
 else 0x2b20000d9bcce))))
 else (bif Nat.ble i 7386 then (bif Nat.ble i 7383 then (bif Nat.ble i 7381 then 0x2b24000d9bcce
 else (bif Nat.ble i 7382 then 0x2b28000d9bcce
 else 0x2b38000d9bcce))
 else (bif Nat.ble i 7384 then 0x2b3c000d9bcce
 else (bif Nat.ble i 7385 then 0x2b48000d9bcce
 else 0x2b4c000d9bcce)))
 else (bif Nat.ble i 7389 then (bif Nat.ble i 7387 then 0x2b54000d9bcce
 else (bif Nat.ble i 7388 then 0x2b5c000d9bcce
 else 0x2b60000d9bcce))
 else (bif Nat.ble i 7390 then 0x2b6c000d9bcce
 else (bif Nat.ble i 7391 then 0x2b70000d9bcce
 else 0x2b78000d9bcce))))))

private def hints432 (i : Nat) : Nat :=
 (bif Nat.ble i 7416 then (bif Nat.ble i 7404 then (bif Nat.ble i 7398 then (bif Nat.ble i 7395 then (bif Nat.ble i 7393 then 0x2b7c000d9bcce
 else (bif Nat.ble i 7394 then 0x2b8c000d9bcce
 else 0x2b90000d9bcce))
 else (bif Nat.ble i 7396 then 0x2b94000d9bcce
 else (bif Nat.ble i 7397 then 0x2b98000d9bcce
 else 0x2b9c000d9bcce)))
 else (bif Nat.ble i 7401 then (bif Nat.ble i 7399 then 0x2ba0000d9bcce
 else (bif Nat.ble i 7400 then 0x2ba4000d9bcce
 else 0x2bac000d9bcce))
 else (bif Nat.ble i 7402 then 0x2bb0000d9bcce
 else (bif Nat.ble i 7403 then 0x2bb8000d9bcce
 else 0x2bbc000d9bcce))))
 else (bif Nat.ble i 7410 then (bif Nat.ble i 7407 then (bif Nat.ble i 7405 then 0x2bc4000d9bcce
 else (bif Nat.ble i 7406 then 0x2bc8000d9bcce
 else 0x2bd8000d9bcce))
 else (bif Nat.ble i 7408 then 0x2bdc000d9bcce
 else (bif Nat.ble i 7409 then 0x2be0000d9bcce
 else 0x2be4000d9bcce)))
 else (bif Nat.ble i 7413 then (bif Nat.ble i 7411 then 0x2be8000d9bcce
 else (bif Nat.ble i 7412 then 0x2bec000d9bcce
 else 0x2bf0000d9bcce))
 else (bif Nat.ble i 7414 then 0x2bf8000d9bcce
 else (bif Nat.ble i 7415 then 0x2bfc000d9bcce
 else 0x2c00000d9bcce)))))
 else (bif Nat.ble i 7428 then (bif Nat.ble i 7422 then (bif Nat.ble i 7419 then (bif Nat.ble i 7417 then 0x2c08000d9bcce
 else (bif Nat.ble i 7418 then 0x2c0c000d9bcce
 else 0x2c14000d9bcce))
 else (bif Nat.ble i 7420 then 0x160c0006d4e2d8da944e
 else (bif Nat.ble i 7421 then 0x160e0006d4e2d8da944e
 else 0x16100006d52348da944e)))
 else (bif Nat.ble i 7425 then (bif Nat.ble i 7423 then 0x16120006d52348da944e
 else (bif Nat.ble i 7424 then 0x16140006d52348da944e
 else 0x16160006d52348da9c5b))
 else (bif Nat.ble i 7426 then 0x16180006d4e2d8da944e
 else (bif Nat.ble i 7427 then 0x161a0006d52348da944e
 else 0x161c0006d52348da9c5b))))
 else (bif Nat.ble i 7434 then (bif Nat.ble i 7431 then (bif Nat.ble i 7429 then 0x161e0006d52348da9c5b
 else (bif Nat.ble i 7430 then 0x16200006d52348da9c5b
 else 0x16220006d52348da944e))
 else (bif Nat.ble i 7432 then 0x16240006d52348da9c5b
 else (bif Nat.ble i 7433 then 0xb1300036a91a46d4e2d8da944e
 else 0xb1400036a91a46d4e2d8da944e)))
 else (bif Nat.ble i 7437 then (bif Nat.ble i 7435 then 0xb1500036a91a46d4e2d8da944e
 else (bif Nat.ble i 7436 then 0x162c0006d4e2d8daa469
 else 0x171e0006d4e2d8da944e))
 else (bif Nat.ble i 7438 then 0x17200006d4e2d8da944e
 else (bif Nat.ble i 7439 then 0x17220006d52348da944e
 else 0x17240006d52348da944e))))))

private def hints480 (i : Nat) : Nat :=
 (bif Nat.ble i 7464 then (bif Nat.ble i 7452 then (bif Nat.ble i 7446 then (bif Nat.ble i 7443 then (bif Nat.ble i 7441 then 0x17260006d52348da944e
 else (bif Nat.ble i 7442 then 0x17280006d52348da944e
 else 0x172a0006d52348da9c5b))
 else (bif Nat.ble i 7444 then 0x172c0006d52348da944e
 else (bif Nat.ble i 7445 then 0x172e0006d52348da9c5b
 else 0xb9800036a91a46d4e2d8da944e)))
 else (bif Nat.ble i 7449 then (bif Nat.ble i 7447 then 0x17320006d4e2d8daa469
 else (bif Nat.ble i 7448 then 0x1b1c0006d4e2d8da944e1b5886e36ad0906d66078dad40a
 else 0x1b1e0006d52348da9c5b1b5886e36ad0906d66078dad40a))
 else (bif Nat.ble i 7450 then 0x3640000d9fe38
 else (bif Nat.ble i 7451 then 0x1b220006d52348da944e1b5886e36af0b46d66078dad40a
 else 0x3648000d9fe38))))
 else (bif Nat.ble i 7458 then (bif Nat.ble i 7455 then (bif Nat.ble i 7453 then 0x364c000d9fe38
 else (bif Nat.ble i 7454 then 0x3650000da9c5b1b5289c36af0b46d5a120dad40a
 else 0x3654000daa4691b538b636af0b46d5a120dad40a))
 else (bif Nat.ble i 7456 then 0x3658000daa4691b5289c36b10dc6d5a120dad40a
 else (bif Nat.ble i 7457 then 0x365c000daa4691b538b636b10dc6d5a120dad40a
 else 0x3660000d9fe38)))
 else (bif Nat.ble i 7461 then (bif Nat.ble i 7459 then 0x3664000d9fe38
 else (bif Nat.ble i 7460 then 0x3668000daa4691b538b636b10dc6d5e168dad40a
 else 0x366c000d9fe38))
 else (bif Nat.ble i 7462 then 0x3670000d9fe38
 else (bif Nat.ble i 7463 then 0x368c000d9fe38
 else 0x3694000d9fe38)))))
 else (bif Nat.ble i 7476 then (bif Nat.ble i 7470 then (bif Nat.ble i 7467 then (bif Nat.ble i 7465 then 0x36ac000d9fe38
 else (bif Nat.ble i 7466 then 0x36b0000d9fe38
 else 0x36b8000d9fe38))
 else (bif Nat.ble i 7468 then 0x36bc000da9c5b1b5289c36af0b46d5a120dacc0f
 else (bif Nat.ble i 7469 then 0x36c0000da9c5b1b5289c36b10dc6d5a120dacc0f
 else 0x36c4000daa4691b538b636b10dc6d5a120dacc0f)))
 else (bif Nat.ble i 7473 then (bif Nat.ble i 7471 then 0x36cc000da9c5b1b5289c36b10dc6d5e168dacc0f
 else (bif Nat.ble i 7472 then 0x36d0000daa4691b5289c36b10dc6d5e168dacc0f
 else 0x36d8000daa4691b538b636b10dc6d5e168dacc0f))
 else (bif Nat.ble i 7474 then 0x36e0000d9fe38
 else (bif Nat.ble i 7475 then 0x36e4000d9fe38
 else 0x36e8000d9fe38))))
 else (bif Nat.ble i 7482 then (bif Nat.ble i 7479 then (bif Nat.ble i 7477 then 0x36ec000d9fe38
 else (bif Nat.ble i 7478 then 0x36f0000d9fe38
 else 0x3700000d9fe38))
 else (bif Nat.ble i 7480 then 0x3704000d9fe38
 else (bif Nat.ble i 7481 then 0x3710000d9fe38
 else 0x3718000d9fe38)))
 else (bif Nat.ble i 7485 then (bif Nat.ble i 7483 then 0x371c000d9fe38
 else (bif Nat.ble i 7484 then 0x3720000d9fe38
 else 0x3728000d9fe38))
 else (bif Nat.ble i 7486 then 0x372c000d9fe38
 else (bif Nat.ble i 7487 then 0x3734000d9fe38
 else 0x3740000d9fe38))))))

private def hints528 (i : Nat) : Nat :=
 (bif Nat.ble i 7512 then (bif Nat.ble i 7500 then (bif Nat.ble i 7494 then (bif Nat.ble i 7491 then (bif Nat.ble i 7489 then 0x3744000d9fe38
 else (bif Nat.ble i 7490 then 0x374c000d9fe38
 else 0x3750000d9fe38))
 else (bif Nat.ble i 7492 then 0x3754000d9fe38
 else (bif Nat.ble i 7493 then 0x6eb8001b5886e36ad0906d66078dad40a
 else 0x6ec0001b5886e36ad0906d66078dad40a)))
 else (bif Nat.ble i 7497 then (bif Nat.ble i 7495 then 0x6ec8001b5886e36ad0906d66078dad40a
 else (bif Nat.ble i 7496 then 0x376c000d9f67e
 else 0x6ee0001b5886e36af0b46d66078dad40a))
 else (bif Nat.ble i 7498 then 0x6ee8001b5886e36af0b46d66078dad40a
 else (bif Nat.ble i 7499 then 0x377c000d9f67e
 else 0xde100036af0b46d5a120dad40a))))
 else (bif Nat.ble i 7506 then (bif Nat.ble i 7503 then (bif Nat.ble i 7501 then 0xde200036af0b46d5a120dad40a
 else (bif Nat.ble i 7502 then 0xde300036af0b46d5a120dad40a
 else 0xde400036b10dc6d5a120dad40a))
 else (bif Nat.ble i 7504 then 0xde500036b10dc6d5a120dad40a
 else (bif Nat.ble i 7505 then 0x379c000d9f67e
 else 0x37a4000d9f67e)))
 else (bif Nat.ble i 7509 then (bif Nat.ble i 7507 then 0xdea00036b10dc6d5e168dad40a
 else (bif Nat.ble i 7508 then 0x37ac000d9f67e
 else 0x37b0000d9f67e))
 else (bif Nat.ble i 7510 then 0x37c4000d9f67e
 else (bif Nat.ble i 7511 then 0x37d4000d9f67e
 else 0x37dc000d9f67e)))))
 else (bif Nat.ble i 7524 then (bif Nat.ble i 7518 then (bif Nat.ble i 7515 then (bif Nat.ble i 7513 then 0x37e0000d9f67e
 else (bif Nat.ble i 7514 then 0x37e4000d9f67e
 else 0xdfa00036af0b46d5a120dacc0f))
 else (bif Nat.ble i 7516 then 0xdfb00036af0b46d5a120dacc0f
 else (bif Nat.ble i 7517 then 0xdfc00036b10dc6d5a120dacc0f
 else 0xdfd00036b10dc6d5a120dacc0f)))
 else (bif Nat.ble i 7521 then (bif Nat.ble i 7519 then 0x37f8000d9f67e
 else (bif Nat.ble i 7520 then 0x3800000d9f67e
 else 0x3804000d9f67e))
 else (bif Nat.ble i 7522 then 0xe0200036b10dc6d5e168dacc0f
 else (bif Nat.ble i 7523 then 0xe0300036b10dc6d5e168dacc0f
 else 0xe0500036b10dc6d5e168dacc0f))))
 else (bif Nat.ble i 7530 then (bif Nat.ble i 7527 then (bif Nat.ble i 7525 then 0x382c000d9f67e
 else (bif Nat.ble i 7526 then 0x3830000d9f67e
 else 0x3834000d9f67e))
 else (bif Nat.ble i 7528 then 0x3838000d9f67e
 else (bif Nat.ble i 7529 then 0x383c000d9f67e
 else 0x3840000d9f67e)))
 else (bif Nat.ble i 7533 then (bif Nat.ble i 7531 then 0x3844000d9f67e
 else (bif Nat.ble i 7532 then 0x384c000d9f67e
 else 0x3850000d9f67e))
 else (bif Nat.ble i 7534 then 0x3860000d9f67e
 else (bif Nat.ble i 7535 then 0x3868000d9f67e
 else 0x386c000d9f67e))))))

private def hints576 (i : Nat) : Nat :=
 (bif Nat.ble i 7560 then (bif Nat.ble i 7548 then (bif Nat.ble i 7542 then (bif Nat.ble i 7539 then (bif Nat.ble i 7537 then 0x3870000d9f67e
 else (bif Nat.ble i 7538 then 0x3874000d9f67e
 else 0x3878000d9f67e))
 else (bif Nat.ble i 7540 then 0x387c000d9f67e
 else (bif Nat.ble i 7541 then 0x3888000d9f67e
 else 0x3890000d9f67e)))
 else (bif Nat.ble i 7545 then (bif Nat.ble i 7543 then 0x3894000d9f67e
 else (bif Nat.ble i 7544 then 0x389c000d9f67e
 else 0x38a0000d9f67e))
 else (bif Nat.ble i 7546 then 0x38a4000d9f67e
 else (bif Nat.ble i 7547 then 0x38a8000d9f67e
 else 0x38ac000d9f67e))))
 else (bif Nat.ble i 7554 then (bif Nat.ble i 7551 then (bif Nat.ble i 7549 then 0x38b0000d9f67e
 else (bif Nat.ble i 7550 then 0x38c0000d9f67e
 else 0x7188001b5785a36ad0906d66078dad40a))
 else (bif Nat.ble i 7552 then 0x7190001b5886e36ad0906d66078dad40a
 else (bif Nat.ble i 7553 then 0x7198001b5886e36ad0906d66078dad40a
 else 0x71b0001b5886e36af0b46d66078dad40a)))
 else (bif Nat.ble i 7557 then (bif Nat.ble i 7555 then 0xe3a00036af0b46d5a120dad40a
 else (bif Nat.ble i 7556 then 0xe3b00036b10dc6d5a120dad40a
 else 0xe3f00036b10dc6d5e168dad40a))
 else (bif Nat.ble i 7558 then 0xe4b00036b10dc6d5e168dacc0f
 else (bif Nat.ble i 7559 then 0x7318001b5886e36ad0906d66078dad40a
 else 0x7330001b5886e36af0b46d66078dad40a)))))
 else (bif Nat.ble i 7572 then (bif Nat.ble i 7566 then (bif Nat.ble i 7563 then (bif Nat.ble i 7561 then 0xe7000036b10dc6d5e168dacc0f
 else (bif Nat.ble i 7562 then 0xe7100036b10dc6d5e168dacc0f
 else 0xe7400036b10dc6d5e168dacc0f))
 else (bif Nat.ble i 7564 then 0x7418001b538b636a51386d66078dad40a
 else (bif Nat.ble i 7565 then 0x7420001b548d236a51386d66078dad40a
 else 0x7428001b548d236a51386d66078dad40a)))
 else (bif Nat.ble i 7569 then (bif Nat.ble i 7567 then 0x3a1c000d9c682
 else (bif Nat.ble i 7568 then 0x7448001b548d236a716c6d66078dad40a
 else 0x7450001b548d236a716c6d66078dad40a))
 else (bif Nat.ble i 7570 then 0x7458001b548d236a716c6d66078dad40a
 else (bif Nat.ble i 7571 then 0x3a30000d9c682
 else 0x3a34000d9c682))))
 else (bif Nat.ble i 7578 then (bif Nat.ble i 7575 then (bif Nat.ble i 7573 then 0xe8e00036a716c6d4a270dad40a
 else (bif Nat.ble i 7574 then 0xe8f00036a716c6d4a270dad40a
 else 0xe9000036a91a46d4a270dad40a))
 else (bif Nat.ble i 7576 then 0x3a44000d9c682
 else (bif Nat.ble i 7577 then 0x3a4c000d9c682
 else 0xe9400036a91a46d4e2d8dad40a)))
 else (bif Nat.ble i 7581 then (bif Nat.ble i 7579 then 0xe9500036a91a46d4e2d8dad40a
 else (bif Nat.ble i 7580 then 0xe9600036a91a46d4e2d8dad40a
 else 0x3a5c000d9c682))
 else (bif Nat.ble i 7582 then 0x3a60000d9c682
 else (bif Nat.ble i 7583 then 0x3a78000d9c682
 else 0x3a7c000d9c682))))))

private def hints624 (i : Nat) : Nat :=
 (bif Nat.ble i 7608 then (bif Nat.ble i 7596 then (bif Nat.ble i 7590 then (bif Nat.ble i 7587 then (bif Nat.ble i 7585 then 0x3a80000d9c682
 else (bif Nat.ble i 7586 then 0x3a90000d9c682
 else 0x3a94000d9c682))
 else (bif Nat.ble i 7588 then 0x3a98000d9c682
 else (bif Nat.ble i 7589 then 0x3a9c000d9c682
 else 0xea800036a716c6d4a270dacc0f)))
 else (bif Nat.ble i 7593 then (bif Nat.ble i 7591 then 0xea900036a716c6d4a270dacc0f
 else (bif Nat.ble i 7592 then 0xeaa00036a91a46d4a270dacc0f
 else 0xeab00036a91a46d4a270dacc0f))
 else (bif Nat.ble i 7594 then 0xeac00036a91a46d4a270dacc0f
 else (bif Nat.ble i 7595 then 0x3ab4000d9c682
 else 0x3ab8000d9c682))))
 else (bif Nat.ble i 7602 then (bif Nat.ble i 7599 then (bif Nat.ble i 7597 then 0xeaf00036a91a46d4e2d8dacc0f
 else (bif Nat.ble i 7598 then 0xeb000036a91a46d4e2d8dacc0f
 else 0xeb100036a91a46d4e2d8dacc0f))
 else (bif Nat.ble i 7600 then 0x3ad0000d9c682
 else (bif Nat.ble i 7601 then 0x3adc000d9c682
 else 0x3ae0000d9c682)))
 else (bif Nat.ble i 7605 then (bif Nat.ble i 7603 then 0x3ae4000d9c682
 else (bif Nat.ble i 7604 then 0x3ae8000d9c682
 else 0x3aec000d9c682))
 else (bif Nat.ble i 7606 then 0x3af0000d9c682
 else (bif Nat.ble i 7607 then 0x3afc000d9c682
 else 0x3b08000d9c682)))))
 else (bif Nat.ble i 7620 then (bif Nat.ble i 7614 then (bif Nat.ble i 7611 then (bif Nat.ble i 7609 then 0x3b0c000d9c682
 else (bif Nat.ble i 7610 then 0x3b10000d9c682
 else 0x3b14000d9c682))
 else (bif Nat.ble i 7612 then 0x3b18000d9c682
 else (bif Nat.ble i 7613 then 0x3b1c000d9c682
 else 0x3b2c000d9c682)))
 else (bif Nat.ble i 7617 then (bif Nat.ble i 7615 then 0x3b3c000d9c682
 else (bif Nat.ble i 7616 then 0x3b40000d9c682
 else 0x3b44000d9c682))
 else (bif Nat.ble i 7618 then 0x3b48000d9c682
 else (bif Nat.ble i 7619 then 0x3b50000d9c682
 else 0x3b54000d9c682))))
 else (bif Nat.ble i 7626 then (bif Nat.ble i 7623 then (bif Nat.ble i 7621 then 0x3b58000d9c682
 else (bif Nat.ble i 7622 then 0x3b5c000d9c682
 else 0x3b60000d9c682))
 else (bif Nat.ble i 7624 then 0x3b68000d9c682
 else (bif Nat.ble i 7625 then 0x3b6c000d9c682
 else 0x76e0001b538b636a51386d66078dad40a)))
 else (bif Nat.ble i 7629 then (bif Nat.ble i 7627 then 0x76e8001b548d236a51386d66078dad40a
 else (bif Nat.ble i 7628 then 0x7710001b548d236a716c6d66078dad40a
 else 0xee600036a91a46d4a270dad40a))
 else (bif Nat.ble i 7630 then 0xee700036a91a46d4a270dad40a
 else (bif Nat.ble i 7631 then 0xeea00036a91a46d4e2d8dad40a
 else 0xefa00036a91a46d4e2d8dacc0f))))))

private def hints672 (i : Nat) : Nat :=
 (bif Nat.ble i 7656 then (bif Nat.ble i 7644 then (bif Nat.ble i 7638 then (bif Nat.ble i 7635 then (bif Nat.ble i 7633 then 0x7890001b548d236a51386d66078dad40a
 else (bif Nat.ble i 7634 then 0x78a0001b548d236a716c6d66078dad40a
 else 0xf1a00036a91a46d4e2d8dad40a))
 else (bif Nat.ble i 7636 then 0xf1d00036a716c6d4a270dacc0f
 else (bif Nat.ble i 7637 then 0xf1e00036a91a46d4e2d8dacc0f
 else 0xf2100036a91a46d4e2d8dacc0f)))
 else (bif Nat.ble i 7641 then (bif Nat.ble i 7639 then 0x1e700006d66078dad40a
 else (bif Nat.ble i 7640 then 0x1e740006d66078dad40a
 else 0x1e7a0006d66078dad40a))
 else (bif Nat.ble i 7642 then 0x1e840006d66078dad40a
 else (bif Nat.ble i 7643 then 0x1e860006d66078dad40a
 else 0x3d18000dad40a))))
 else (bif Nat.ble i 7650 then (bif Nat.ble i 7647 then (bif Nat.ble i 7645 then 0x3d74000dacc0f
 else (bif Nat.ble i 7646 then 0x1edc0006d66078dad40a
 else 0x3dcc000dad40a))
 else (bif Nat.ble i 7648 then 0x3de8000dacc0f
 else (bif Nat.ble i 7649 then 0x3dec000dacc0f
 else 0x3df0000dacc0f)))
 else (bif Nat.ble i 7653 then (bif Nat.ble i 7651 then 0x3df4000dacc0f
 else (bif Nat.ble i 7652 then 0x3df8000dacc0f
 else 0x3dfc000dacc0f))
 else (bif Nat.ble i 7654 then 0x3e04000dacc0f
 else (bif Nat.ble i 7655 then 0x3e10000dacc0f
 else 0x7d20001b5684836a91a46d4a270dabc2d)))))
 else (bif Nat.ble i 7668 then (bif Nat.ble i 7662 then (bif Nat.ble i 7659 then (bif Nat.ble i 7657 then 0x3e94000d9c682
 else (bif Nat.ble i 7658 then 0x7d30001b548d236a716c6d5e168dab424
 else 0x7d38001b548d236a716c6d5e168dab424))
 else (bif Nat.ble i 7660 then 0x3ea0000d9c682
 else (bif Nat.ble i 7661 then 0x3ea4000d9c682
 else 0x7d50001b538b636a51386d621b8dab424)))
 else (bif Nat.ble i 7665 then (bif Nat.ble i 7663 then 0x7d58001b538b636a51386d621b8dab424
 else (bif Nat.ble i 7664 then 0x7d60001b548d236a51386d621b8dab424
 else 0x7d68001b548d236a51386d621b8dab424))
 else (bif Nat.ble i 7666 then 0x3eb8000d9c682
 else (bif Nat.ble i 7667 then 0x7d78001b548d236a716c6d621b8dab424
 else 0x7d88001b548d236a716c6d621b8dab424))))
 else (bif Nat.ble i 7674 then (bif Nat.ble i 7671 then (bif Nat.ble i 7669 then 0x3ecc000d9c682
 else (bif Nat.ble i 7670 then 0x3ed0000d9c682
 else 0x3ed4000d9c682))
 else (bif Nat.ble i 7672 then 0x3ed8000d9c682
 else (bif Nat.ble i 7673 then 0x3edc000d9c682
 else 0x3ee4000d9f67e)))
 else (bif Nat.ble i 7677 then (bif Nat.ble i 7675 then 0x3ee8000d9f67e
 else (bif Nat.ble i 7676 then 0x3eec000d9f67e
 else 0x3ef0000d9f67e))
 else (bif Nat.ble i 7678 then 0x3ef4000d9fe38
 else (bif Nat.ble i 7679 then 0x3ef8000d9fe38
 else 0xfbf0003671a086cfb3f0d9fe38))))))

private def hints720 (i : Nat) : Nat :=
 (bif Nat.ble i 7704 then (bif Nat.ble i 7692 then (bif Nat.ble i 7686 then (bif Nat.ble i 7683 then (bif Nat.ble i 7681 then 0xfc00003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7682 then 0xfc10003671a086cfb3f0d9fe38
 else 0xfc20003671a086cfb3f0d9fe38))
 else (bif Nat.ble i 7684 then 0x3f0c000d9fe38
 else (bif Nat.ble i 7685 then 0xfc40003671a086cfb3f0d9fe38
 else 0xfc50003671a086cfb3f0d9fe38)))
 else (bif Nat.ble i 7689 then (bif Nat.ble i 7687 then 0xfc60003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7688 then 0xfc70003671a086cfb3f0d9fe38
 else 0x7e40001b538b636a51386d621b8dabc2d))
 else (bif Nat.ble i 7690 then 0x7e48001b538b636a51386d621b8dabc2d
 else (bif Nat.ble i 7691 then 0x7e50001b538b636a51386d621b8dabc2d
 else 0x7e58001b548d236a51386d621b8dabc2d))))
 else (bif Nat.ble i 7698 then (bif Nat.ble i 7695 then (bif Nat.ble i 7693 then 0x7e60001b548d236a51386d621b8dabc2d
 else (bif Nat.ble i 7694 then 0x7e68001b548d236a51386d621b8dabc2d
 else 0x3f38000d9c682))
 else (bif Nat.ble i 7696 then 0x7e78001b548d236a716c6d621b8dabc2d
 else (bif Nat.ble i 7697 then 0x7e80001b548d236a716c6d621b8dabc2d
 else 0x7e90001b548d236a716c6d621b8dabc2d)))
 else (bif Nat.ble i 7701 then (bif Nat.ble i 7699 then 0x3f58000d9c682
 else (bif Nat.ble i 7700 then 0x3f5c000d9c682
 else 0x3f64000d9c682))
 else (bif Nat.ble i 7702 then 0x3f68000d9c682
 else (bif Nat.ble i 7703 then 0x3f70000d9c682
 else 0x3f74000d9c682)))))
 else (bif Nat.ble i 7716 then (bif Nat.ble i 7710 then (bif Nat.ble i 7707 then (bif Nat.ble i 7705 then 0x3f78000d9c682
 else (bif Nat.ble i 7706 then 0x3f7c000d9f67e
 else 0x3f80000d9fe38))
 else (bif Nat.ble i 7708 then 0xfe10003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7709 then 0x3f88000d9fe38
 else 0xfe30003671a086cfb3f0d9fe38)))
 else (bif Nat.ble i 7713 then (bif Nat.ble i 7711 then 0xfe40003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7712 then 0x3f94000d9f67e
 else 0x3f98000d9f67e))
 else (bif Nat.ble i 7714 then 0x3f9c000d9fe38
 else (bif Nat.ble i 7715 then 0x3fa0000d9fe38
 else 0xfe90003671a086cfb3f0d9fe38))))
 else (bif Nat.ble i 7722 then (bif Nat.ble i 7719 then (bif Nat.ble i 7717 then 0xfea0003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7718 then 0x3fac000d9fe38
 else 0xfec0003671a086cfb3f0d9fe38))
 else (bif Nat.ble i 7720 then 0xfed0003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7721 then 0xfee0003671a086cfb3f0d9fe38
 else 0x3fbc000d9fe38)))
 else (bif Nat.ble i 7725 then (bif Nat.ble i 7723 then 0xff00003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7724 then 0xff10003671a086cfb3f0d9fe38
 else 0xff20003671a086cfb3f0d9fe38))
 else (bif Nat.ble i 7726 then 0xff30003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7727 then 0x3fd4000d9f67e
 else 0xff60003671a086cfb3f0d9fe38))))))

private def hints768 (i : Nat) : Nat :=
 (bif Nat.ble i 7752 then (bif Nat.ble i 7740 then (bif Nat.ble i 7734 then (bif Nat.ble i 7731 then (bif Nat.ble i 7729 then 0xff70003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7730 then 0xff80003671a086cfb3f0d9fe38
 else 0xff90003671a086cfb3f0d9fe38))
 else (bif Nat.ble i 7732 then 0x3fe8000d9fe38
 else (bif Nat.ble i 7733 then 0x3fec000d9fe38
 else 0xffc0003671a086cfb3f0d9fe38)))
 else (bif Nat.ble i 7737 then (bif Nat.ble i 7735 then 0xffd0003671a086cfb3f0d9fe38
 else (bif Nat.ble i 7736 then 0x3ff8000d9f67e
 else 0x3ffc000d9c682))
 else (bif Nat.ble i 7738 then 0x4000000d9c682
 else (bif Nat.ble i 7739 then 0x4004000d9f67e
 else 0x8010001b538b636a51386d5e168dab424))))
 else (bif Nat.ble i 7746 then (bif Nat.ble i 7743 then (bif Nat.ble i 7741 then 0x8018001b548d236a51386d5e168dab424
 else (bif Nat.ble i 7742 then 0x8030001b548d236a716c6d5e168dab424
 else 0x8040001b538b636a51386d621b8dab424))
 else (bif Nat.ble i 7744 then 0x8048001b548d236a51386d621b8dab424
 else (bif Nat.ble i 7745 then 0x8050001b548d236a51386d621b8dab424
 else 0x8068001b548d236a716c6d621b8dab424)))
 else (bif Nat.ble i 7749 then (bif Nat.ble i 7747 then 0x4054000d9fe38
 else (bif Nat.ble i 7748 then 0x4058000d9fe38
 else 0x405c000d9fe38))
 else (bif Nat.ble i 7750 then 0x4060000d9fe38
 else (bif Nat.ble i 7751 then 0x4064000d9fe38
 else 0x4068000d9fe38)))))
 else (bif Nat.ble i 7764 then (bif Nat.ble i 7758 then (bif Nat.ble i 7755 then (bif Nat.ble i 7753 then 0x406c000d9fe38
 else (bif Nat.ble i 7754 then 0x4070000d9fe38
 else 0x4074000d9fe38))
 else (bif Nat.ble i 7756 then 0x4078000d9fe38
 else (bif Nat.ble i 7757 then 0x80f8001b548d236a51386d621b8dabc2d
 else 0x8100001b548d236a51386d621b8dabc2d)))
 else (bif Nat.ble i 7761 then (bif Nat.ble i 7759 then 0x8108001b548d236a716c6d621b8dabc2d
 else (bif Nat.ble i 7760 then 0x40ac000d9fe38
 else 0x40b0000d9fe38))
 else (bif Nat.ble i 7762 then 0x40b4000d9fe38
 else (bif Nat.ble i 7763 then 0x40b8000d9fe38
 else 0x40bc000d9fe38))))
 else (bif Nat.ble i 7770 then (bif Nat.ble i 7767 then (bif Nat.ble i 7765 then 0x40c4000d9fe38
 else (bif Nat.ble i 7766 then 0x40c8000d9fe38
 else 0x40cc000d9fe38))
 else (bif Nat.ble i 7768 then 0x40d0000d9fe38
 else (bif Nat.ble i 7769 then 0x40d4000d9fe38
 else 0x40d8000d9fe38)))
 else (bif Nat.ble i 7773 then (bif Nat.ble i 7771 then 0x40e8000d9fe38
 else (bif Nat.ble i 7772 then 0x40ec000d9fe38
 else 0x40f0000d9fe38))
 else (bif Nat.ble i 7774 then 0x81f8001b548d236a716c6d5e168dab424
 else (bif Nat.ble i 7775 then 0x8210001b548d236a51386d621b8dab424
 else 0x8218001b548d236a716c6d621b8dab424))))))

private def hints816 (i : Nat) : Nat :=
 (bif Nat.ble i 7800 then (bif Nat.ble i 7788 then (bif Nat.ble i 7782 then (bif Nat.ble i 7779 then (bif Nat.ble i 7777 then 0x4120000d9fe38
 else (bif Nat.ble i 7778 then 0x4124000d9fe38
 else 0x4128000d9fe38))
 else (bif Nat.ble i 7780 then 0x8258001b538b636a51386d621b8dabc2d
 else (bif Nat.ble i 7781 then 0x8260001b538b636a51386d621b8dabc2d
 else 0x8270001b548d236a716c6d621b8dabc2d)))
 else (bif Nat.ble i 7785 then (bif Nat.ble i 7783 then 0x4154000d9fe38
 else (bif Nat.ble i 7784 then 0x4158000d9fe38
 else 0x415c000d9fe38))
 else (bif Nat.ble i 7786 then 0x4160000d9fe38
 else (bif Nat.ble i 7787 then 0x4168000d9fe38
 else 0x416c000d9fe38))))
 else (bif Nat.ble i 7794 then (bif Nat.ble i 7791 then (bif Nat.ble i 7789 then 0x4170000d9fe38
 else (bif Nat.ble i 7790 then 0x4174000d9fe38
 else 0x20bc0006d5e168dab424))
 else (bif Nat.ble i 7792 then 0x20ca0006d621b8dab424
 else (bif Nat.ble i 7793 then 0x20d40006d621b8dab424
 else 0x41cc000d9f67e)))
 else (bif Nat.ble i 7797 then (bif Nat.ble i 7795 then 0x41d0000d9f67e
 else (bif Nat.ble i 7796 then 0x41d4000d9f67e
 else 0x41d8000d9f67e))
 else (bif Nat.ble i 7798 then 0x41dc000d9f67e
 else (bif Nat.ble i 7799 then 0x41e0000d9f67e
 else 0x41e4000d9f67e)))))
 else (bif Nat.ble i 7812 then (bif Nat.ble i 7806 then (bif Nat.ble i 7803 then (bif Nat.ble i 7801 then 0x41e8000d9f67e
 else (bif Nat.ble i 7802 then 0x20f60006d621b8dabc2d
 else 0x21000006d621b8dabc2d))
 else (bif Nat.ble i 7804 then 0x4224000d9f67e
 else (bif Nat.ble i 7805 then 0x4228000d9f67e
 else 0x422c000d9f67e)))
 else (bif Nat.ble i 7809 then (bif Nat.ble i 7807 then 0x423c000d9f67e
 else (bif Nat.ble i 7808 then 0x4240000d9f67e
 else 0x4244000d9f67e))
 else (bif Nat.ble i 7810 then 0x4248000d9f67e
 else (bif Nat.ble i 7811 then 0x424c000d9f67e
 else 0x4250000d9f67e))))
 else (bif Nat.ble i 7818 then (bif Nat.ble i 7815 then (bif Nat.ble i 7813 then 0x4258000d9f67e
 else (bif Nat.ble i 7814 then 0x425c000d9f67e
 else 0x4260000d9f67e))
 else (bif Nat.ble i 7816 then 0x4264000d9f67e
 else (bif Nat.ble i 7817 then 0x4268000d9f67e
 else 0x426c000d9f67e)))
 else (bif Nat.ble i 7821 then (bif Nat.ble i 7819 then 0x4270000d9f67e
 else (bif Nat.ble i 7820 then 0x4274000d9f67e
 else 0x213c0006d5e168dab424))
 else (bif Nat.ble i 7822 then 0x213e0006d5e168dab424
 else (bif Nat.ble i 7823 then 0x21400006d621b8dab424
 else 0x21460006d621b8dab424))))))

private def hints864 (i : Nat) : Nat :=
 (bif Nat.ble i 7848 then (bif Nat.ble i 7836 then (bif Nat.ble i 7830 then (bif Nat.ble i 7827 then (bif Nat.ble i 7825 then 0x429c000d9f67e
 else (bif Nat.ble i 7826 then 0x42a0000d9f67e
 else 0x42a4000d9f67e))
 else (bif Nat.ble i 7828 then 0x42a8000d9f67e
 else (bif Nat.ble i 7829 then 0x42ac000d9f67e
 else 0x21580006d621b8dabc2d)))
 else (bif Nat.ble i 7833 then (bif Nat.ble i 7831 then 0x215a0006d621b8dabc2d
 else (bif Nat.ble i 7832 then 0x215c0006d621b8dabc2d
 else 0x42c4000d9f67e))
 else (bif Nat.ble i 7834 then 0x42c8000d9f67e
 else (bif Nat.ble i 7835 then 0x42cc000d9f67e
 else 0x42d0000d9f67e))))
 else (bif Nat.ble i 7842 then (bif Nat.ble i 7839 then (bif Nat.ble i 7837 then 0x42d4000d9f67e
 else (bif Nat.ble i 7838 then 0x42d8000d9f67e
 else 0x42dc000d9f67e))
 else (bif Nat.ble i 7840 then 0x42e0000d9f67e
 else (bif Nat.ble i 7841 then 0x21880006d4e2d8da944e
 else 0x21960006d52348da944e)))
 else (bif Nat.ble i 7845 then (bif Nat.ble i 7843 then 0x219a0006d52348da944e
 else (bif Nat.ble i 7844 then 0x219c0006d52348da944e
 else 0x4350000d9c682))
 else (bif Nat.ble i 7846 then 0x4354000d9c682
 else (bif Nat.ble i 7847 then 0x4358000d9c682
 else 0x4360000d9c682)))))
 else (bif Nat.ble i 7860 then (bif Nat.ble i 7854 then (bif Nat.ble i 7851 then (bif Nat.ble i 7849 then 0x4364000d9c682
 else (bif Nat.ble i 7850 then 0x4368000d9c682
 else 0x436c000d9c682))
 else (bif Nat.ble i 7852 then 0x21b80006d52348da9c5b
 else (bif Nat.ble i 7853 then 0x21bc0006d52348da9c5b
 else 0x21be0006d52348da9c5b)))
 else (bif Nat.ble i 7857 then (bif Nat.ble i 7855 then 0x4398000d9c682
 else (bif Nat.ble i 7856 then 0x439c000d9c682
 else 0x43a0000d9c682))
 else (bif Nat.ble i 7858 then 0x43a4000d9c682
 else (bif Nat.ble i 7859 then 0x43a8000d9c682
 else 0x43b8000d9c682))))
 else (bif Nat.ble i 7866 then (bif Nat.ble i 7863 then (bif Nat.ble i 7861 then 0x43bc000d9c682
 else (bif Nat.ble i 7862 then 0x43c0000d9c682
 else 0x43c4000d9c682))
 else (bif Nat.ble i 7864 then 0x43c8000d9c682
 else (bif Nat.ble i 7865 then 0x43cc000d9c682
 else 0x43d0000d9c682)))
 else (bif Nat.ble i 7869 then (bif Nat.ble i 7867 then 0x43d8000d9c682
 else (bif Nat.ble i 7868 then 0x43e8000d9c682
 else 0x43ec000d9c682))
 else (bif Nat.ble i 7870 then 0x43f0000d9c682
 else (bif Nat.ble i 7871 then 0x43f4000d9c682
 else 0x43f8000d9c682))))))

private def hints912 (i : Nat) : Nat :=
 (bif Nat.ble i 7896 then (bif Nat.ble i 7884 then (bif Nat.ble i 7878 then (bif Nat.ble i 7875 then (bif Nat.ble i 7873 then 0x43fc000d9c682
 else (bif Nat.ble i 7874 then 0x4400000d9c682
 else 0x4404000d9c682))
 else (bif Nat.ble i 7876 then 0x4408000d9c682
 else (bif Nat.ble i 7877 then 0x440c000d9c682
 else 0x220c0006d4e2d8da944e)))
 else (bif Nat.ble i 7881 then (bif Nat.ble i 7879 then 0x220e0006d4e2d8da944e
 else (bif Nat.ble i 7880 then 0x22100006d4e2d8da944e
 else 0x22120006d4e2d8da944e))
 else (bif Nat.ble i 7882 then 0x22140006d4e2d8da944e
 else (bif Nat.ble i 7883 then 0x221a0006d52348da944e
 else 0x221c0006d52348da944e))))
 else (bif Nat.ble i 7890 then (bif Nat.ble i 7887 then (bif Nat.ble i 7885 then 0x4448000d9c682
 else (bif Nat.ble i 7886 then 0x444c000d9c682
 else 0x4450000d9c682))
 else (bif Nat.ble i 7888 then 0x4454000d9c682
 else (bif Nat.ble i 7889 then 0x4458000d9c682
 else 0x445c000d9c682)))
 else (bif Nat.ble i 7893 then (bif Nat.ble i 7891 then 0x4460000d9c682
 else (bif Nat.ble i 7892 then 0x4464000d9c682
 else 0x22340006d52348da9c5b))
 else (bif Nat.ble i 7894 then 0x22360006d52348da9c5b
 else (bif Nat.ble i 7895 then 0x22380006d52348da9c5b
 else 0x223c0006d52348da9c5b)))))
 else (bif Nat.ble i 7908 then (bif Nat.ble i 7902 then (bif Nat.ble i 7899 then (bif Nat.ble i 7897 then 0x4490000d9c682
 else (bif Nat.ble i 7898 then 0x4494000d9c682
 else 0x4498000d9c682))
 else (bif Nat.ble i 7900 then 0x449c000d9c682
 else (bif Nat.ble i 7901 then 0x44a0000d9c682
 else 0x44a4000d9c682)))
 else (bif Nat.ble i 7905 then (bif Nat.ble i 7903 then 0x44a8000d9c682
 else (bif Nat.ble i 7904 then 0x44ac000d9c682
 else 0x44b0000d9c682))
 else (bif Nat.ble i 7906 then 0x44b4000d9c682
 else (bif Nat.ble i 7907 then 0x44b8000d9c682
 else 0x44bc000d9c682))))
 else (bif Nat.ble i 7914 then (bif Nat.ble i 7911 then (bif Nat.ble i 7909 then 0x4da8000d9e842
 else (bif Nat.ble i 7910 then 0x4e44000d99878
 else 0x4ed8000d9b0be))
 else (bif Nat.ble i 7912 then 0x5794000d9e842
 else (bif Nat.ble i 7913 then 0x57ec000d9e842
 else 0x5818000d9e842)))
 else (bif Nat.ble i 7917 then (bif Nat.ble i 7915 then 0x5820000d9e842
 else (bif Nat.ble i 7916 then 0x5848000d9e842
 else 0x5860000d9e842))
 else (bif Nat.ble i 7918 then 0x5864000d9e842
 else (bif Nat.ble i 7919 then 0x5e14000d99878
 else 0x5e70000d99878))))))

private def hints960 (i : Nat) : Nat :=
 (bif Nat.ble i 7944 then (bif Nat.ble i 7932 then (bif Nat.ble i 7926 then (bif Nat.ble i 7923 then (bif Nat.ble i 7921 then 0x5ea4000d99878
 else (bif Nat.ble i 7922 then 0x5eb0000d99878
 else 0x5edc000d99878))
 else (bif Nat.ble i 7924 then 0x5ef8000d99878
 else (bif Nat.ble i 7925 then 0x5f04000d99878
 else 0x6234000d9b0be)))
 else (bif Nat.ble i 7929 then (bif Nat.ble i 7927 then 0x6264000d9b0be
 else (bif Nat.ble i 7928 then 0x626c000d9b0be
 else 0x6284000d9b0be))
 else (bif Nat.ble i 7930 then 0x62a0000d9b0be
 else (bif Nat.ble i 7931 then 0x62a8000d9b0be
 else 0x6350000daad96))))
 else (bif Nat.ble i 7938 then (bif Nat.ble i 7935 then (bif Nat.ble i 7933 then 0x636c000d9b0be
 else (bif Nat.ble i 7934 then 0x6370000d9b0be
 else 0x6374000d9b0be))
 else (bif Nat.ble i 7936 then 0x69a0000dacc0f
 else (bif Nat.ble i 7937 then 0x69c4000dabc2d
 else 0x69cc000dabc2d)))
 else (bif Nat.ble i 7941 then (bif Nat.ble i 7939 then 0x69d0000dabc2d
 else (bif Nat.ble i 7940 then 0x69dc000dac437
 else 0x69e8000da9c5b))
 else (bif Nat.ble i 7942 then 0x69ec000da9c5b
 else (bif Nat.ble i 7943 then 0x69f0000da9c5b
 else 0x69f4000da9c5b)))))
 else (bif Nat.ble i 7956 then (bif Nat.ble i 7950 then (bif Nat.ble i 7947 then (bif Nat.ble i 7945 then 0x69f8000da9c5b
 else (bif Nat.ble i 7946 then 0x69fc000da9c5b
 else 0x6a04000daa469))
 else (bif Nat.ble i 7948 then 0x6a08000daa469
 else (bif Nat.ble i 7949 then 0x6a0c000daa469
 else 0x6ba0000da8d9b)))
 else (bif Nat.ble i 7953 then (bif Nat.ble i 7951 then 0x6ba4000da8d9b
 else (bif Nat.ble i 7952 then 0x6ba8000da8d9b
 else 0x6bac000da8d9b))
 else (bif Nat.ble i 7954 then 0x6bb0000da8d9b
 else (bif Nat.ble i 7955 then 0x6bb4000da8d9b
 else 0x6bb8000da8d9b))))
 else (bif Nat.ble i 7962 then (bif Nat.ble i 7959 then (bif Nat.ble i 7957 then 0x6bbc000da8d9b
 else (bif Nat.ble i 7958 then 0x6bc4000da85a0
 else 0x6bc8000da85a0))
 else (bif Nat.ble i 7960 then 0x6bcc000da85a0
 else (bif Nat.ble i 7961 then 0x6bd0000da85a0
 else 0x6bd4000da85a0)))
 else (bif Nat.ble i 7965 then (bif Nat.ble i 7963 then 0x6bd8000da85a0
 else (bif Nat.ble i 7964 then 0x6bdc000da85a0
 else 0x6be0000da85a0))
 else (bif Nat.ble i 7966 then 0x6be4000da85a0
 else (bif Nat.ble i 7967 then 0x6be8000da85a0
 else 0x6bec000da85a0))))))

private def hints1008 (i : Nat) : Nat :=
 (bif Nat.ble i 7992 then (bif Nat.ble i 7980 then (bif Nat.ble i 7974 then (bif Nat.ble i 7971 then (bif Nat.ble i 7969 then 0x6bf0000da85a0
 else (bif Nat.ble i 7970 then 0x6bf4000da85a0
 else 0x6bf8000da85a0))
 else (bif Nat.ble i 7972 then 0x6bfc000da85a0
 else (bif Nat.ble i 7973 then 0x1b4200036ad0906d5e168dac437
 else 0x36860006d66078dad40a)))
 else (bif Nat.ble i 7977 then (bif Nat.ble i 7975 then 0x368a0006d42d00da8d9b
 else (bif Nat.ble i 7976 then 0x368e0006d4a270da9c5b
 else 0x1b4900036ad0906d5e168dac437))
 else (bif Nat.ble i 7978 then 0x1b4c00036ad0906d5e168dac437
 else (bif Nat.ble i 7979 then 0x6d34000da85a0
 else 0xd870001b0134a36496a8646ad30c8e5b0))))
 else (bif Nat.ble i 7986 then (bif Nat.ble i 7983 then (bif Nat.ble i 7981 then 0x3ac0006e50288dc9809
 else (bif Nat.ble i 7982 then 0x2040001a087483430ea
 else 0x2040001a0075033f8e9))
 else (bif Nat.ble i 7984 then 0x5be0006f60320dc3828021a8ae3e050986e18138f80c25
 else (bif Nat.ble i 7985 then 0x37100007c1217803a431
 else 0xa98001f300ca3e4a0bc7c06128f98c2e)))
 else (bif Nat.ble i 7989 then (bif Nat.ble i 7987 then 0x2ee00026302204d28de
 else (bif Nat.ble i 7988 then 0x382c00002c23a803b446
 else 0x1b8100034df05401c60c8311816))
 else (bif Nat.ble i 7990 then 0x3df80006df40a8dc101c18e982c31d104001ca100f9a81d
 else (bif Nat.ble i 7991 then 0x37420000ae22a00384101f36026023d18464820f0c8fc17
 else 0x69b8000f7e41c)))))
 else (bif Nat.ble i 8004 then (bif Nat.ble i 7998 then (bif Nat.ble i 7995 then (bif Nat.ble i 7993 then 0x6e14000f9c415
 else (bif Nat.ble i 7994 then 0x7b9c000f9c81c
 else 0x7b98000f9c81c))
 else (bif Nat.ble i 7996 then 0x6d90000f9c81c
 else (bif Nat.ble i 7997 then 0x6d8c000f9c81c
 else 0x6d88000f9c81c)))
 else (bif Nat.ble i 8001 then (bif Nat.ble i 7999 then 0x7b94000f9c81c
 else (bif Nat.ble i 8000 then 0x322c0007c58d08f8719c
 else 0x31ce00069ac0b0f9c415))
 else (bif Nat.ble i 8002 then 0xd2400066728b8ccdd0006861d431f945463ee7f00404eb
 else (bif Nat.ble i 8003 then 0x2b8000371e1486e842a008fc6b02a58c0374c1bc6e4c2f8f9c415
 else 0x1a58000d584fe))))
 else (bif Nat.ble i 8010 then (bif Nat.ble i 8007 then (bif Nat.ble i 8005 then 0x65b8000d939b1
 else (bif Nat.ble i 8006 then 0x63ec000d528fe
 else 0x6aa4000ccdd00))
 else (bif Nat.ble i 8008 then 0x157000069f2020fcc40863f67f00415181941a2c32813fc7d108a8d508e9
 else (bif Nat.ble i 8009 then 0x6500000d538ff
 else 0xdc30001f3185c32ff09c03de1c8dc503a)))
 else (bif Nat.ble i 8013 then (bif Nat.ble i 8011 then 0x6a7c00033f8d4
 else (bif Nat.ble i 8012 then 0xf580007e9232356845c0aba810350101
 else 0x6508000d58916))
 else (bif Nat.ble i 8014 then 0xd1c00063f28a8c7dcfe
 else (bif Nat.ble i 8015 then 0x37c4000026232804cc73
 else 0xd4a000666a8b8cccd0006801aa353b3487d267380814ea))))))

private def hints1056 (i : Nat) : Nat :=
 (bif Nat.ble i 8040 then (bif Nat.ble i 8028 then (bif Nat.ble i 8022 then (bif Nat.ble i 8019 then (bif Nat.ble i 8017 then 0x31c00006a76690d51ce7
 else (bif Nat.ble i 8018 then 0x6cb4000d2d5b3
 else 0x7c14000dc704f))
 else (bif Nat.ble i 8020 then 0x7d4c000f85c5c
 else (bif Nat.ble i 8021 then 0x6ca4000cf7db2
 else 0x7d2c000d4ecd2)))
 else (bif Nat.ble i 8025 then (bif Nat.ble i 8023 then 0x6f00000d4ecd2
 else (bif Nat.ble i 8024 then 0xfda000049e818081d00
 else 0x63d8000d4b0bf))
 else (bif Nat.ble i 8026 then 0x6a1c000c99c9b
 else (bif Nat.ble i 8027 then 0x19bc000d43489
 else 0x667000326722864de600c9b4ad))))
 else (bif Nat.ble i 8034 then (bif Nat.ble i 8031 then (bif Nat.ble i 8029 then 0x6a5c000c9c4c0
 else (bif Nat.ble i 8030 then 0xcd6000664a4e0cc848b
 else 0xccf0000256a2e04db4002d689085b010c))
 else (bif Nat.ble i 8032 then 0xcec000682e4e8d04c8c
 else (bif Nat.ble i 8033 then 0x67b4000d8c1ad
 else 0x6c78000d2c5ae)))
 else (bif Nat.ble i 8037 then (bif Nat.ble i 8035 then 0x1fa000198045832e08a
 else (bif Nat.ble i 8036 then 0x65a0000f8c1a2
 else 0x76200009191c40b52100f9ec80))
 else (bif Nat.ble i 8038 then 0x186400000e693801c5100037a4c006d43c6a3c558fad899
 else (bif Nat.ble i 8039 then 0x4b200039ae29c1d38318f9ec80
 else 0x6a14000c6f088)))))
 else (bif Nat.ble i 8052 then (bif Nat.ble i 8046 then (bif Nat.ble i 8043 then (bif Nat.ble i 8041 then 0x7da0000d47c99
 else (bif Nat.ble i 8042 then 0x31e400019b4448fb309a
 else 0xcb20007d6a450d42c88))
 else (bif Nat.ble i 8044 then 0x7d3c000050c66
 else (bif Nat.ble i 8045 then 0x21c00037b61c86e1813811ac591f3185c37140e864961c807b430
 else 0x3710000648e1c8c9142f)))
 else (bif Nat.ble i 8049 then (bif Nat.ble i 8047 then 0x7c30000dc885d
 else (bif Nat.ble i 8048 then 0x1bda000043719003ea2e8dc985e00fb8d83ede1ac08d62c807cc50
 else 0x31e40007d6c4d03368891a93932331d22c664a608cc8cae))
 else (bif Nat.ble i 8050 then 0x7bc00006292bc1162590f9e4c6
 else (bif Nat.ble i 8051 then 0x1c0200001f91e808de41810ec81
 else 0xcb68001f1b34436526c467a2d18cf65b2))))
 else (bif Nat.ble i 8058 then (bif Nat.ble i 8055 then (bif Nat.ble i 8053 then 0xcc30001b8d0a237261b003ea2f0f9405d
 else (bif Nat.ble i 8054 then 0x1f6b000352726403fa4d8cc8cae
 else 0x1968000d42c88))
 else (bif Nat.ble i 8056 then 0x341000019f04e833b88c
 else (bif Nat.ble i 8057 then 0x16cc00047428b88ea522
 else 0x1b89000324f0e4649a178c92426)))
 else (bif Nat.ble i 8061 then (bif Nat.ble i 8059 then 0x450c000c237401881e823199d147befa10c1e725187ce4c31a3cac7beb938d6697a
 else (bif Nat.ble i 8060 then 0x6adc000c7112c
 else 0x7df0000d60d45))
 else (bif Nat.ble i 8062 then 0x3ef600060876d0c0b6c3
 else (bif Nat.ble i 8063 then 0x1aa0000d5cd2e
 else 0x8a280018c3e88317dca4615f570f7b6af))))))

private def hints1104 (i : Nat) : Nat :=
 (bif Nat.ble i 8088 then (bif Nat.ble i 8076 then (bif Nat.ble i 8070 then (bif Nat.ble i 8067 then (bif Nat.ble i 8065 then 0xd8c000669aa40cd252f
 else (bif Nat.ble i 8066 then 0xc8c8001f163423e1e67065aace8fa29b0
 else 0x6464000f8b1a1))
 else (bif Nat.ble i 8068 then 0x1aac000d5d52e
 else (bif Nat.ble i 8069 then 0x7c40000cefd9e
 else 0x132800005e279807c445)))
 else (bif Nat.ble i 8073 then (bif Nat.ble i 8071 then 0x7dfc000d5c52d
 else (bif Nat.ble i 8072 then 0x6c680000eea8801d550c03beae8075d5c190825a320e5186c90d80c7e9ab
 else 0xfb580018f593431e72247d745f8c9b49b))
 else (bif Nat.ble i 8074 then 0x7dac000d43489
 else (bif Nat.ble i 8075 then 0xd3e000076e8080ed4d6
 else 0x1968000d43489))))
 else (bif Nat.ble i 8082 then (bif Nat.ble i 8079 then (bif Nat.ble i 8077 then 0xfcc00008566d007a41e
 else (bif Nat.ble i 8078 then 0x108e0000acebf81595641b7f01c3241078647e0b8f9c415
 else 0x3eb800063ca448c7acbf))
 else (bif Nat.ble i 8080 then 0x1bd200008574c80d1e980f9c415
 else (bif Nat.ble i 8081 then 0x6790000d8c1ad
 else 0xfe0003f182707dac4d8d43489)))
 else (bif Nat.ble i 8085 then (bif Nat.ble i 8083 then 0x227e000663e570cc84c1
 else (bif Nat.ble i 8084 then 0x227e000664a608cc8cae
 else 0x3e9c00065068b0ca04ff))
 else (bif Nat.ble i 8086 then 0xd5700006a163c0d3eba03410d61f959d231f73f863e6698c7e515
 else (bif Nat.ble i 8087 then 0x7e38000d67d61
 else 0x1aae0000d42c781a7d74)))))
 else (bif Nat.ble i 8100 then (bif Nat.ble i 8094 then (bif Nat.ble i 8091 then (bif Nat.ble i 8089 then 0x667c000d59d00
 else (bif Nat.ble i 8090 then 0x352c000d67d61
 else 0x7e68000c9fd161f4d9fe3f2c35063ee7f0c7e515))
 else (bif Nat.ble i 8092 then 0x847000359f5840422be00f7d7f
 else (bif Nat.ble i 8093 then 0x63c4000f82c4f
 else 0xfb00037261b07c3035807d45e)))
 else (bif Nat.ble i 8097 then (bif Nat.ble i 8095 then 0x6a1c00032c88a
 else (bif Nat.ble i 8096 then 0x7ab00004052c8079a580f9e4c6
 else 0xac8000fce1641b7f01c3241078647e0b8f9c415))
 else (bif Nat.ble i 8098 then 0x1ac800035705141ae4a4035d92d
 else (bif Nat.ble i 8099 then 0x6e6800008dc3d00f7874025d0d003ce0c0dc38391b7f02e03a90a0074e070f9c415
 else 0x1b9a00002370f403de1d0f9c415))))
 else (bif Nat.ble i 8106 then (bif Nat.ble i 8103 then (bif Nat.ble i 8101 then 0x94c00027647904108ef
 else (bif Nat.ble i 8102 then 0x6a78000c7cce8
 else 0x4518000c3a70c1867db63103d0461f3930c30ec4))
 else (bif Nat.ble i 8104 then 0x1ac4000d67d61
 else (bif Nat.ble i 8105 then 0x20e0006b30b10d63161
 else 0xfd380018cee2231a5d186347958f7c6dc18c8e203199d14632f950f7bec51aaf2283ea23f47da4558d871aa)))
 else (bif Nat.ble i 8109 then (bif Nat.ble i 8107 then 0x18000f9c81c
 else (bif Nat.ble i 8108 then 0x38000f9c81c
 else 0x6c000f9c81c))
 else (bif Nat.ble i 8110 then 0x74000f9c81c
 else (bif Nat.ble i 8111 then 0x78000f9c81c
 else 0x7c000f9c81c))))))

private def hints1152 (i : Nat) : Nat :=
 (bif Nat.ble i 8136 then (bif Nat.ble i 8124 then (bif Nat.ble i 8118 then (bif Nat.ble i 8115 then (bif Nat.ble i 8113 then 0x80000f9c81c
 else (bif Nat.ble i 8114 then 0x84000f9c81c
 else 0x88000f9c81c))
 else (bif Nat.ble i 8116 then 0x6dec000f9c415
 else (bif Nat.ble i 8117 then 0x6df8000f9c415
 else 0x6dfc000f9c415)))
 else (bif Nat.ble i 8121 then (bif Nat.ble i 8119 then 0x6e00000f9c415
 else (bif Nat.ble i 8120 then 0x6e04000f9c415
 else 0x6e0c000f9c415))
 else (bif Nat.ble i 8122 then 0x6e10000f9c415
 else (bif Nat.ble i 8123 then 0x6e5c000f9c415
 else 0x6e60000f9c415))))
 else (bif Nat.ble i 8130 then (bif Nat.ble i 8127 then (bif Nat.ble i 8125 then 0x6e64000f9c415
 else (bif Nat.ble i 8126 then 0x6e68000f9c415
 else 0x6e6c000f9c415))
 else (bif Nat.ble i 8128 then 0x6e70000f9c415
 else (bif Nat.ble i 8129 then 0x6e74000f9c415
 else 0x6e78000f9c415)))
 else (bif Nat.ble i 8133 then (bif Nat.ble i 8131 then 0x6e7c000f9c415
 else (bif Nat.ble i 8132 then 0x6e80000f9c415
 else 0x1b5c000f9f44a))
 else (bif Nat.ble i 8134 then 0x1b60000f9f44a
 else (bif Nat.ble i 8135 then 0x1b64000f9f44a
 else 0x1b68000f9f44a)))))
 else (bif Nat.ble i 8148 then (bif Nat.ble i 8142 then (bif Nat.ble i 8139 then (bif Nat.ble i 8137 then 0x1b6c000f9f44a
 else (bif Nat.ble i 8138 then 0x1b70000f9f44a
 else 0x1b74000f9f44a))
 else (bif Nat.ble i 8140 then 0x1b78000f9f44a
 else (bif Nat.ble i 8141 then 0x1b7c000f9f44a
 else 0x1b80000f9f44a)))
 else (bif Nat.ble i 8145 then (bif Nat.ble i 8143 then 0x1b84000f9f44a
 else (bif Nat.ble i 8144 then 0x1b88000f9f44a
 else 0x1b8c000f9f44a))
 else (bif Nat.ble i 8146 then 0x1b94000f9f44a
 else (bif Nat.ble i 8147 then 0x1b98000f9f44a
 else 0x1ba0000f9f44a))))
 else (bif Nat.ble i 8154 then (bif Nat.ble i 8151 then (bif Nat.ble i 8149 then 0x1ba4000f9f44a
 else (bif Nat.ble i 8150 then 0x1bb4000f9f44a
 else 0x1bb8000f9f44a))
 else (bif Nat.ble i 8152 then 0x1bbc000f9f44a
 else (bif Nat.ble i 8153 then 0x1bc4000f9f44a
 else 0x1bc8000f9f44a)))
 else (bif Nat.ble i 8157 then (bif Nat.ble i 8155 then 0x1bcc000f9f44a
 else (bif Nat.ble i 8156 then 0x1bd4000f9f44a
 else 0x1bd8000f9f44a))
 else (bif Nat.ble i 8158 then 0x1bdc000f9f44a
 else (bif Nat.ble i 8159 then 0x1be0000f9f44a
 else 0x1be4000f9f44a))))))

private def hints1200 (i : Nat) : Nat :=
 (bif Nat.ble i 8184 then (bif Nat.ble i 8172 then (bif Nat.ble i 8166 then (bif Nat.ble i 8163 then (bif Nat.ble i 8161 then 0x1bf4000f9f44a
 else (bif Nat.ble i 8162 then 0x1bfc000f9f44a
 else 0x1c00000f9f44a))
 else (bif Nat.ble i 8164 then 0x1c08000f9f44a
 else (bif Nat.ble i 8165 then 0x1c0c000f9f44a
 else 0x1c18000f9f44a)))
 else (bif Nat.ble i 8169 then (bif Nat.ble i 8167 then 0x1c1c000f9f44a
 else (bif Nat.ble i 8168 then 0x1c20000f9f44a
 else 0x1c2c000f9f44a))
 else (bif Nat.ble i 8170 then 0x1c34000f9f44a
 else (bif Nat.ble i 8171 then 0x1c38000f9f44a
 else 0x1c3c000f9f44a))))
 else (bif Nat.ble i 8178 then (bif Nat.ble i 8175 then (bif Nat.ble i 8173 then 0x1c40000f9f44a
 else (bif Nat.ble i 8174 then 0x6e88000f9c415
 else 0x6e8c000f9c415))
 else (bif Nat.ble i 8176 then 0x6e90000f9c415
 else (bif Nat.ble i 8177 then 0x6e94000f9c415
 else 0x6e98000f9c415)))
 else (bif Nat.ble i 8181 then (bif Nat.ble i 8179 then 0x6e9c000f9c415
 else (bif Nat.ble i 8180 then 0x6ea0000f9c415
 else 0x6ea4000f9c415))
 else (bif Nat.ble i 8182 then 0x6ea8000f9c415
 else (bif Nat.ble i 8183 then 0x6eac000f9c415
 else 0x6eb0000f9c415)))))
 else (bif Nat.ble i 8196 then (bif Nat.ble i 8190 then (bif Nat.ble i 8187 then (bif Nat.ble i 8185 then 0x6eb8000f9c415
 else (bif Nat.ble i 8186 then 0x6ebc000f9c415
 else 0x1c80000f9ec80))
 else (bif Nat.ble i 8188 then 0x1c84000f9ec80
 else (bif Nat.ble i 8189 then 0x1c88000f9ec80
 else 0x1c8c000f9ec80)))
 else (bif Nat.ble i 8193 then (bif Nat.ble i 8191 then 0x1c90000f9ec80
 else (bif Nat.ble i 8192 then 0x1c98000f9ec80
 else 0x1c9c000f9ec80))
 else (bif Nat.ble i 8194 then 0x1ca4000f9ec80
 else (bif Nat.ble i 8195 then 0x1ca8000f9ec80
 else 0x1cb0000f9ec80))))
 else (bif Nat.ble i 8202 then (bif Nat.ble i 8199 then (bif Nat.ble i 8197 then 0x1cb4000f9ec80
 else (bif Nat.ble i 8198 then 0x1cb8000f9ec80
 else 0x1cbc000f9ec80))
 else (bif Nat.ble i 8200 then 0x1cc4000f9ec80
 else (bif Nat.ble i 8201 then 0x1ccc000f9ec80
 else 0x1cd0000f9ec80)))
 else (bif Nat.ble i 8205 then (bif Nat.ble i 8203 then 0x1ce4000f9ec80
 else (bif Nat.ble i 8204 then 0x1ce8000f9ec80
 else 0x1cec000f9ec80))
 else (bif Nat.ble i 8206 then 0x1cf4000f9ec80
 else (bif Nat.ble i 8207 then 0x1cfc000f9ec80
 else 0x1d00000f9ec80))))))

private def hints1248 (i : Nat) : Nat :=
 (bif Nat.ble i 8232 then (bif Nat.ble i 8220 then (bif Nat.ble i 8214 then (bif Nat.ble i 8211 then (bif Nat.ble i 8209 then 0x1d08000f9ec80
 else (bif Nat.ble i 8210 then 0x1d0c000f9ec80
 else 0x1d10000f9ec80))
 else (bif Nat.ble i 8212 then 0x1d14000f9ec80
 else (bif Nat.ble i 8213 then 0x1d18000f9ec80
 else 0x1d1c000f9ec80)))
 else (bif Nat.ble i 8217 then (bif Nat.ble i 8215 then 0x1d2c000f9ec80
 else (bif Nat.ble i 8216 then 0x1d30000f9ec80
 else 0x1d38000f9ec80))
 else (bif Nat.ble i 8218 then 0x1d3c000f9ec80
 else (bif Nat.ble i 8219 then 0x1d40000f9ec80
 else 0x1d44000f9ec80))))
 else (bif Nat.ble i 8226 then (bif Nat.ble i 8223 then (bif Nat.ble i 8221 then 0x1d48000f9ec80
 else (bif Nat.ble i 8222 then 0x1d54000f9ec80
 else 0x1d58000f9ec80))
 else (bif Nat.ble i 8224 then 0x1d5c000f9ec80
 else (bif Nat.ble i 8225 then 0x1d64000f9ec80
 else 0x1d68000f9ec80)))
 else (bif Nat.ble i 8229 then (bif Nat.ble i 8227 then 0x1d6c000f9ec80
 else (bif Nat.ble i 8228 then 0x1d74000f9ec80
 else 0x1d78000f9ec80))
 else (bif Nat.ble i 8230 then 0x1d84000f9ec80
 else (bif Nat.ble i 8231 then 0x1d88000f9ec80
 else 0x1d8c000f9ec80)))))
 else (bif Nat.ble i 8244 then (bif Nat.ble i 8238 then (bif Nat.ble i 8235 then (bif Nat.ble i 8233 then 0x1d90000f9ec80
 else (bif Nat.ble i 8234 then 0x1d94000f9ec80
 else 0x6ec4000f9c415))
 else (bif Nat.ble i 8236 then 0x6ec8000f9c415
 else (bif Nat.ble i 8237 then 0x6ecc000f9c415
 else 0x6ed0000f9c415)))
 else (bif Nat.ble i 8241 then (bif Nat.ble i 8239 then 0x6ed4000f9c415
 else (bif Nat.ble i 8240 then 0x6ed8000f9c415
 else 0x6edc000f9c415))
 else (bif Nat.ble i 8242 then 0x6ee0000f9c415
 else (bif Nat.ble i 8243 then 0x6ee4000f9c415
 else 0x6ee8000f9c415))))
 else (bif Nat.ble i 8250 then (bif Nat.ble i 8247 then (bif Nat.ble i 8245 then 0x6eec000f9c415
 else (bif Nat.ble i 8246 then 0x6ef0000f9c415
 else 0x6ef8000f9c415))
 else (bif Nat.ble i 8248 then 0x6efc000f9c415
 else (bif Nat.ble i 8249 then 0x1ddc000f9e4c6
 else 0x1de0000f9e4c6)))
 else (bif Nat.ble i 8253 then (bif Nat.ble i 8251 then 0x1de8000f9e4c6
 else (bif Nat.ble i 8252 then 0x1df4000f9e4c6
 else 0x1dfc000f9e4c6))
 else (bif Nat.ble i 8254 then 0x1e00000f9e4c6
 else (bif Nat.ble i 8255 then 0x1e08000f9e4c6
 else 0x1e0c000f9e4c6))))))

private def hints1296 (i : Nat) : Nat :=
 (bif Nat.ble i 8280 then (bif Nat.ble i 8268 then (bif Nat.ble i 8262 then (bif Nat.ble i 8259 then (bif Nat.ble i 8257 then 0x1e14000f9e4c6
 else (bif Nat.ble i 8258 then 0x1e18000f9e4c6
 else 0x1e20000f9e4c6))
 else (bif Nat.ble i 8260 then 0x1e28000f9e4c6
 else (bif Nat.ble i 8261 then 0x1e2c000f9e4c6
 else 0x1e34000f9e4c6)))
 else (bif Nat.ble i 8265 then (bif Nat.ble i 8263 then 0x1e38000f9e4c6
 else (bif Nat.ble i 8264 then 0x1e40000f9e4c6
 else 0x1e44000f9e4c6))
 else (bif Nat.ble i 8266 then 0x1e4c000f9e4c6
 else (bif Nat.ble i 8267 then 0x1e50000f9e4c6
 else 0x1e54000f9e4c6))))
 else (bif Nat.ble i 8274 then (bif Nat.ble i 8271 then (bif Nat.ble i 8269 then 0x1e58000f9e4c6
 else (bif Nat.ble i 8270 then 0x1e60000f9e4c6
 else 0x1e64000f9e4c6))
 else (bif Nat.ble i 8272 then 0x1e78000f9e4c6
 else (bif Nat.ble i 8273 then 0x1e80000f9e4c6
 else 0x1e84000f9e4c6)))
 else (bif Nat.ble i 8277 then (bif Nat.ble i 8275 then 0x1e90000f9e4c6
 else (bif Nat.ble i 8276 then 0x1e98000f9e4c6
 else 0x1e9c000f9e4c6))
 else (bif Nat.ble i 8278 then 0x1ea0000f9e4c6
 else (bif Nat.ble i 8279 then 0x1ea8000f9e4c6
 else 0x1eac000f9e4c6)))))
 else (bif Nat.ble i 8292 then (bif Nat.ble i 8286 then (bif Nat.ble i 8283 then (bif Nat.ble i 8281 then 0x1eb8000f9e4c6
 else (bif Nat.ble i 8282 then 0x1ebc000f9e4c6
 else 0x1ec4000f9e4c6))
 else (bif Nat.ble i 8284 then 0x1ec8000f9e4c6
 else (bif Nat.ble i 8285 then 0x1edc000f9e4c6
 else 0x1ee0000f9e4c6)))
 else (bif Nat.ble i 8289 then (bif Nat.ble i 8287 then 0x1eec000f9e4c6
 else (bif Nat.ble i 8288 then 0x1ef0000f9e4c6
 else 0x1ef4000f9e4c6))
 else (bif Nat.ble i 8290 then 0x1ef8000f9e4c6
 else (bif Nat.ble i 8291 then 0x1f00000f9e4c6
 else 0x1f04000f9e4c6))))
 else (bif Nat.ble i 8298 then (bif Nat.ble i 8295 then (bif Nat.ble i 8293 then 0x1f18000f9e4c6
 else (bif Nat.ble i 8294 then 0x1f1c000f9e4c6
 else 0x1f20000f9e4c6))
 else (bif Nat.ble i 8296 then 0x1f24000f9e4c6
 else (bif Nat.ble i 8297 then 0x1f30000f9e4c6
 else 0x1f34000f9e4c6)))
 else (bif Nat.ble i 8301 then (bif Nat.ble i 8299 then 0x1f3c000f9e4c6
 else (bif Nat.ble i 8300 then 0x1f40000f9e4c6
 else 0x1f50000f9e4c6))
 else (bif Nat.ble i 8302 then 0x1f54000f9e4c6
 else (bif Nat.ble i 8303 then 0x1f58000f9e4c6
 else 0x1f60000f9e4c6))))))

private def hints1344 (i : Nat) : Nat :=
 (bif Nat.ble i 8328 then (bif Nat.ble i 8316 then (bif Nat.ble i 8310 then (bif Nat.ble i 8307 then (bif Nat.ble i 8305 then 0x6f04000f9c415
 else (bif Nat.ble i 8306 then 0x6f08000f9c415
 else 0x6f0c000f9c415))
 else (bif Nat.ble i 8308 then 0x6f10000f9c415
 else (bif Nat.ble i 8309 then 0x6f14000f9c415
 else 0x6f18000f9c415)))
 else (bif Nat.ble i 8313 then (bif Nat.ble i 8311 then 0x6f1c000f9c415
 else (bif Nat.ble i 8312 then 0x6f20000f9c415
 else 0x6f24000f9c415))
 else (bif Nat.ble i 8314 then 0x6f28000f9c415
 else (bif Nat.ble i 8315 then 0x6f2c000f9c415
 else 0x6f34000f9c415))))
 else (bif Nat.ble i 8322 then (bif Nat.ble i 8319 then (bif Nat.ble i 8317 then 0x6f38000f9c415
 else (bif Nat.ble i 8318 then 0x6f3c000f9c415
 else 0x6f40000f9c415))
 else (bif Nat.ble i 8320 then 0x6f44000f9c415
 else (bif Nat.ble i 8321 then 0x6f48000f9c415
 else 0x6f4c000f9c415)))
 else (bif Nat.ble i 8325 then (bif Nat.ble i 8323 then 0x6f50000f9c415
 else (bif Nat.ble i 8324 then 0x6f54000f9c415
 else 0x6f5c000f9c415))
 else (bif Nat.ble i 8326 then 0x7478000f9c415
 else (bif Nat.ble i 8327 then 0x747c000f9c415
 else 0x7480000f9c415)))))
 else (bif Nat.ble i 8340 then (bif Nat.ble i 8334 then (bif Nat.ble i 8331 then (bif Nat.ble i 8329 then 0x7484000f9c415
 else (bif Nat.ble i 8330 then 0x7490000f9c415
 else 0x3674000f9de34))
 else (bif Nat.ble i 8332 then 0x3678000f9de34
 else (bif Nat.ble i 8333 then 0x367c000f9de34
 else 0x3680000f9de34)))
 else (bif Nat.ble i 8337 then (bif Nat.ble i 8335 then 0x3684000f9fdfe
 else (bif Nat.ble i 8336 then 0x3688000f9fdfe
 else 0x3a4e0007cef1a0f9fdfe))
 else (bif Nat.ble i 8338 then 0x3690000f9fdfe
 else (bif Nat.ble i 8339 then 0x3a500007cef1a0f9fdfe
 else 0x369c000f9de34))))
 else (bif Nat.ble i 8346 then (bif Nat.ble i 8343 then (bif Nat.ble i 8341 then 0x36a0000f9de34
 else (bif Nat.ble i 8342 then 0x36a4000f9de34
 else 0x36a8000f9fdfe))
 else (bif Nat.ble i 8344 then 0x3a520007cef1a0f9fdfe
 else (bif Nat.ble i 8345 then 0x3a540007cef1a0f9fdfe
 else 0x36b4000f9fdfe)))
 else (bif Nat.ble i 8349 then (bif Nat.ble i 8347 then 0x3a560007cef1a0f9fdfe
 else (bif Nat.ble i 8348 then 0x74b0000f9c415
 else 0x74b4000f9c415))
 else (bif Nat.ble i 8350 then 0x74b8000f9c415
 else (bif Nat.ble i 8351 then 0x74bc000f9c415
 else 0x74c0000f9c415))))))

private def hints1392 (i : Nat) : Nat :=
 (bif Nat.ble i 8376 then (bif Nat.ble i 8364 then (bif Nat.ble i 8358 then (bif Nat.ble i 8355 then (bif Nat.ble i 8353 then 0x74c4000f9c415
 else (bif Nat.ble i 8354 then 0x36f4000f9de34
 else 0x36f8000f9de34))
 else (bif Nat.ble i 8356 then 0x36fc000f9fdfe
 else (bif Nat.ble i 8357 then 0x3a6e0007cef1a0f9fdfe
 else 0x3a700007cef1a0f9fdfe)))
 else (bif Nat.ble i 8361 then (bif Nat.ble i 8359 then 0x3708000f9de34
 else (bif Nat.ble i 8360 then 0x370c000f9de34
 else 0x3a720007cef1a0f9fdfe))
 else (bif Nat.ble i 8362 then 0x3714000f9fdfe
 else (bif Nat.ble i 8363 then 0x3a740007cef1a0f9fdfe
 else 0x3a760007cef1a0f9fdfe))))
 else (bif Nat.ble i 8370 then (bif Nat.ble i 8367 then (bif Nat.ble i 8365 then 0x3a780007cef1a0f9fdfe
 else (bif Nat.ble i 8366 then 0x3724000f9fdfe
 else 0x3a7a0007cef1a0f9fdfe))
 else (bif Nat.ble i 8368 then 0x3a7c0007cef1a0f9fdfe
 else (bif Nat.ble i 8369 then 0x3730000f9fdfe
 else 0x3a7e0007cef1a0f9fdfe)))
 else (bif Nat.ble i 8373 then (bif Nat.ble i 8371 then 0x3738000f9de34
 else (bif Nat.ble i 8372 then 0x373c000f9de34
 else 0x3a800007cef1a0f9fdfe))
 else (bif Nat.ble i 8374 then 0x3a820007cef1a0f9fdfe
 else (bif Nat.ble i 8375 then 0x3748000f9fdfe
 else 0x3a840007cef1a0f9fdfe)))))
 else (bif Nat.ble i 8388 then (bif Nat.ble i 8382 then (bif Nat.ble i 8379 then (bif Nat.ble i 8377 then 0x3a860007cef1a0f9fdfe
 else (bif Nat.ble i 8378 then 0x3a880007cef1a0f9fdfe
 else 0x7530000f9c415))
 else (bif Nat.ble i 8380 then 0x7534000f9c415
 else (bif Nat.ble i 8381 then 0x7538000f9c415
 else 0x753c000f9c415)))
 else (bif Nat.ble i 8385 then (bif Nat.ble i 8383 then 0x7540000f9c415
 else (bif Nat.ble i 8384 then 0x754c000f9c415
 else 0x37b4000f9d67a))
 else (bif Nat.ble i 8386 then 0x37b8000f9d67a
 else (bif Nat.ble i 8387 then 0x37bc000f9fdfe
 else 0x37c0000f9fdfe))))
 else (bif Nat.ble i 8394 then (bif Nat.ble i 8391 then (bif Nat.ble i 8389 then 0x3aac0007ceb3d0f9fdfe
 else (bif Nat.ble i 8390 then 0x37c8000f9d67a
 else 0x37cc000f9d67a))
 else (bif Nat.ble i 8392 then 0x37d0000f9fdfe
 else (bif Nat.ble i 8393 then 0x3aae0007ceb3d0f9fdfe
 else 0x37d8000f9fdfe)))
 else (bif Nat.ble i 8397 then (bif Nat.ble i 8395 then 0x3ab00007ceb3d0f9fdfe
 else (bif Nat.ble i 8396 then 0x3ab20007ceb3d0f9fdfe
 else 0x3ab40007ceb3d0f9fdfe))
 else (bif Nat.ble i 8398 then 0x756c000f9c415
 else (bif Nat.ble i 8399 then 0x7570000f9c415
 else 0x7574000f9c415))))))

private def hints1440 (i : Nat) : Nat :=
 (bif Nat.ble i 8424 then (bif Nat.ble i 8412 then (bif Nat.ble i 8406 then (bif Nat.ble i 8403 then (bif Nat.ble i 8401 then 0x7578000f9c415
 else (bif Nat.ble i 8402 then 0x7588000f9c415
 else 0x758c000f9c415))
 else (bif Nat.ble i 8404 then 0x7590000f9c415
 else (bif Nat.ble i 8405 then 0x3848000f9d67a
 else 0x3ad80007ceb3d0f9fdfe)))
 else (bif Nat.ble i 8409 then (bif Nat.ble i 8407 then 0x3ada0007ceb3d0f9fdfe
 else (bif Nat.ble i 8408 then 0x3854000f9d67a
 else 0x3858000f9fdfe))
 else (bif Nat.ble i 8410 then 0x385c000f9fdfe
 else (bif Nat.ble i 8411 then 0x3adc0007ceb3d0f9fdfe
 else 0x3864000f9fdfe))))
 else (bif Nat.ble i 8418 then (bif Nat.ble i 8415 then (bif Nat.ble i 8413 then 0x3ade0007ceb3d0f9fdfe
 else (bif Nat.ble i 8414 then 0x3ae00007ceb3d0f9fdfe
 else 0x3ae20007ceb3d0f9fdfe))
 else (bif Nat.ble i 8416 then 0x3ae40007ceb3d0f9fdfe
 else (bif Nat.ble i 8417 then 0x3ae60007ceb3d0f9fdfe
 else 0x3ae80007ceb3d0f9fdfe)))
 else (bif Nat.ble i 8421 then (bif Nat.ble i 8419 then 0x3884000f9d67a
 else (bif Nat.ble i 8420 then 0x3aea0007ceb3d0f9fdfe
 else 0x388c000f9d67a))
 else (bif Nat.ble i 8422 then 0x3aec0007ceb3d0f9fdfe
 else (bif Nat.ble i 8423 then 0x3aee0007ceb3d0f9fdfe
 else 0x3898000f9fdfe)))))
 else (bif Nat.ble i 8436 then (bif Nat.ble i 8430 then (bif Nat.ble i 8427 then (bif Nat.ble i 8425 then 0x3af00007ceb3d0f9fdfe
 else (bif Nat.ble i 8426 then 0x3af20007ceb3d0f9fdfe
 else 0x3af40007ceb3d0f9fdfe))
 else (bif Nat.ble i 8428 then 0x3af60007ceb3d0f9fdfe
 else (bif Nat.ble i 8429 then 0x3af80007ceb3d0f9fdfe
 else 0x3afa0007ceb3d0f9fdfe)))
 else (bif Nat.ble i 8433 then (bif Nat.ble i 8431 then 0x3afc0007ceb3d0f9fdfe
 else (bif Nat.ble i 8432 then 0x760c000f9c415
 else 0x7610000f9c415))
 else (bif Nat.ble i 8434 then 0x7614000f9c415
 else (bif Nat.ble i 8435 then 0x3910000f9fdfe
 else 0x3914000f9fdfe))))
 else (bif Nat.ble i 8442 then (bif Nat.ble i 8439 then (bif Nat.ble i 8437 then 0x3918000f9fdfe
 else (bif Nat.ble i 8438 then 0x391c000f9fdfe
 else 0x3920000f9fdfe))
 else (bif Nat.ble i 8440 then 0x3924000f9fdfe
 else (bif Nat.ble i 8441 then 0x3928000f9fdfe
 else 0x7618000f9c415)))
 else (bif Nat.ble i 8445 then (bif Nat.ble i 8443 then 0x3948000f9fdfe
 else (bif Nat.ble i 8444 then 0x394c000f9fdfe
 else 0x3950000f9fdfe))
 else (bif Nat.ble i 8446 then 0x395c000f9fdfe
 else (bif Nat.ble i 8447 then 0x3960000f9fdfe
 else 0x396c000f9fdfe))))))

private def hints1488 (i : Nat) : Nat :=
 (bif Nat.ble i 8472 then (bif Nat.ble i 8460 then (bif Nat.ble i 8454 then (bif Nat.ble i 8451 then (bif Nat.ble i 8449 then 0x3970000f9fdfe
 else (bif Nat.ble i 8450 then 0x3974000f9fdfe
 else 0x3978000f9fdfe))
 else (bif Nat.ble i 8452 then 0x397c000f9fdfe
 else (bif Nat.ble i 8453 then 0x3980000f9fdfe
 else 0x39a8000f9fdfe)))
 else (bif Nat.ble i 8457 then (bif Nat.ble i 8455 then 0x39b4000f9fdfe
 else (bif Nat.ble i 8456 then 0x39b8000f9fdfe
 else 0x39bc000f9fdfe))
 else (bif Nat.ble i 8458 then 0x7624000f9c415
 else (bif Nat.ble i 8459 then 0x7628000f9c415
 else 0x762c000f9c415))))
 else (bif Nat.ble i 8466 then (bif Nat.ble i 8463 then (bif Nat.ble i 8461 then 0x39f8000f9fdfe
 else (bif Nat.ble i 8462 then 0x39fc000f9fdfe
 else 0x3a04000f9fdfe))
 else (bif Nat.ble i 8464 then 0x3a08000f9fdfe
 else (bif Nat.ble i 8465 then 0x7654000f9c415
 else 0x7658000f9c415)))
 else (bif Nat.ble i 8469 then (bif Nat.ble i 8467 then 0x765c000f9c415
 else (bif Nat.ble i 8468 then 0x7668000f9c415
 else 0x766c000f9c415))
 else (bif Nat.ble i 8470 then 0x7670000f9c415
 else (bif Nat.ble i 8471 then 0x3a64000f9d67a
 else 0x3a68000f9d67a)))))
 else (bif Nat.ble i 8484 then (bif Nat.ble i 8478 then (bif Nat.ble i 8475 then (bif Nat.ble i 8473 then 0x3a6c000f9de34
 else (bif Nat.ble i 8474 then 0x3a70000f9de34
 else 0x3a74000f9de34))
 else (bif Nat.ble i 8476 then 0x3b3e0007ceb3d0f9de34
 else (bif Nat.ble i 8477 then 0x3b400007ceb3d0f9de34
 else 0x3b420007ceb3d0f9de34)))
 else (bif Nat.ble i 8481 then (bif Nat.ble i 8479 then 0x3a8c000f9de34
 else (bif Nat.ble i 8480 then 0x3b440007ceb3d0f9de34
 else 0x3b460007ceb3d0f9de34))
 else (bif Nat.ble i 8482 then 0x3b480007ceb3d0f9de34
 else (bif Nat.ble i 8483 then 0x3b4a0007ceb3d0f9de34
 else 0x7698000f9c415))))
 else (bif Nat.ble i 8490 then (bif Nat.ble i 8487 then (bif Nat.ble i 8485 then 0x769c000f9c415
 else (bif Nat.ble i 8486 then 0x76a0000f9c415
 else 0x76a4000f9c415))
 else (bif Nat.ble i 8488 then 0x76a8000f9c415
 else (bif Nat.ble i 8489 then 0x76b4000f9c415
 else 0x76b8000f9c415)))
 else (bif Nat.ble i 8493 then (bif Nat.ble i 8491 then 0x76bc000f9c415
 else (bif Nat.ble i 8492 then 0x3af4000f9d67a
 else 0x3af8000f9de34))
 else (bif Nat.ble i 8494 then 0x3b6e0007ceb3d0f9de34
 else (bif Nat.ble i 8495 then 0x3b00000f9d67a
 else 0x3b04000f9de34))))))

private def hints1536 (i : Nat) : Nat :=
 (bif Nat.ble i 8520 then (bif Nat.ble i 8508 then (bif Nat.ble i 8502 then (bif Nat.ble i 8499 then (bif Nat.ble i 8497 then 0x3b700007ceb3d0f9de34
 else (bif Nat.ble i 8498 then 0x3b720007ceb3d0f9de34
 else 0x3b740007ceb3d0f9de34))
 else (bif Nat.ble i 8500 then 0x3b760007ceb3d0f9de34
 else (bif Nat.ble i 8501 then 0x3b780007ceb3d0f9de34
 else 0x3b7a0007ceb3d0f9de34)))
 else (bif Nat.ble i 8505 then (bif Nat.ble i 8503 then 0x3b20000f9d67a
 else (bif Nat.ble i 8504 then 0x3b24000f9de34
 else 0x3b28000f9de34))
 else (bif Nat.ble i 8506 then 0x3b7c0007ceb3d0f9de34
 else (bif Nat.ble i 8507 then 0x3b30000f9d67a
 else 0x3b38000f9d67a))))
 else (bif Nat.ble i 8514 then (bif Nat.ble i 8511 then (bif Nat.ble i 8509 then 0x3b7e0007ceb3d0f9de34
 else (bif Nat.ble i 8510 then 0x3b800007ceb3d0f9de34
 else 0x3b820007ceb3d0f9de34))
 else (bif Nat.ble i 8512 then 0x3b840007ceb3d0f9de34
 else (bif Nat.ble i 8513 then 0x3b4c000f9de34
 else 0x3b860007ceb3d0f9de34)))
 else (bif Nat.ble i 8517 then (bif Nat.ble i 8515 then 0x3b880007ceb3d0f9de34
 else (bif Nat.ble i 8516 then 0x3b8a0007ceb3d0f9de34
 else 0x3b8c0007ceb3d0f9de34))
 else (bif Nat.ble i 8518 then 0x7734000f9c415
 else (bif Nat.ble i 8519 then 0x7738000f9c415
 else 0x773c000f9c415)))))
 else (bif Nat.ble i 8532 then (bif Nat.ble i 8526 then (bif Nat.ble i 8523 then (bif Nat.ble i 8521 then 0x3bcc000f9de34
 else (bif Nat.ble i 8522 then 0x3bd0000f9de34
 else 0x3bd4000f9de34))
 else (bif Nat.ble i 8524 then 0x3bd8000f9de34
 else (bif Nat.ble i 8525 then 0x3bdc000f9de34
 else 0x3be0000f9de34)))
 else (bif Nat.ble i 8529 then (bif Nat.ble i 8527 then 0x3be4000f9de34
 else (bif Nat.ble i 8528 then 0x7740000f9c415
 else 0x3c0c000f9de34))
 else (bif Nat.ble i 8530 then 0x3c10000f9de34
 else (bif Nat.ble i 8531 then 0x3c18000f9de34
 else 0x3c1c000f9de34))))
 else (bif Nat.ble i 8538 then (bif Nat.ble i 8535 then (bif Nat.ble i 8533 then 0x3c20000f9de34
 else (bif Nat.ble i 8534 then 0x3c24000f9de34
 else 0x3c28000f9de34))
 else (bif Nat.ble i 8536 then 0x3c30000f9de34
 else (bif Nat.ble i 8537 then 0x3c38000f9de34
 else 0x3c3c000f9de34)))
 else (bif Nat.ble i 8541 then (bif Nat.ble i 8539 then 0x3c40000f9de34
 else (bif Nat.ble i 8540 then 0x3c44000f9de34
 else 0x774c000f9c415))
 else (bif Nat.ble i 8542 then 0x7750000f9c415
 else (bif Nat.ble i 8543 then 0x7754000f9c415
 else 0x7758000f9c415))))))

private def hints1584 (i : Nat) : Nat :=
 (bif Nat.ble i 8568 then (bif Nat.ble i 8556 then (bif Nat.ble i 8550 then (bif Nat.ble i 8547 then (bif Nat.ble i 8545 then 0x3cb8000f9de34
 else (bif Nat.ble i 8546 then 0x3cbc000f9de34
 else 0x3cc0000f9de34))
 else (bif Nat.ble i 8548 then 0x3cc4000f9de34
 else (bif Nat.ble i 8549 then 0x3cc8000f9de34
 else 0x3ccc000f9de34)))
 else (bif Nat.ble i 8553 then (bif Nat.ble i 8551 then 0x3cd4000f9de34
 else (bif Nat.ble i 8552 then 0x3cd8000f9de34
 else 0x7770000f9c415))
 else (bif Nat.ble i 8554 then 0x3d58000f9d67a
 else (bif Nat.ble i 8555 then 0x3d60000f9d67a
 else 0x3d64000f9d67a))))
 else (bif Nat.ble i 8562 then (bif Nat.ble i 8559 then (bif Nat.ble i 8557 then 0x3d68000f9d67a
 else (bif Nat.ble i 8558 then 0x3d6c000f9d67a
 else 0x3d70000f9d67a))
 else (bif Nat.ble i 8560 then 0x7774000f9c415
 else (bif Nat.ble i 8561 then 0x3d90000f9d67a
 else 0x3d94000f9d67a)))
 else (bif Nat.ble i 8565 then (bif Nat.ble i 8563 then 0x3d98000f9d67a
 else (bif Nat.ble i 8564 then 0x3d9c000f9d67a
 else 0x3da4000f9d67a))
 else (bif Nat.ble i 8566 then 0x3da8000f9d67a
 else (bif Nat.ble i 8567 then 0x3dac000f9d67a
 else 0x3db4000f9d67a)))))
 else (bif Nat.ble i 8580 then (bif Nat.ble i 8574 then (bif Nat.ble i 8571 then (bif Nat.ble i 8569 then 0x777c000f9c415
 else (bif Nat.ble i 8570 then 0x3dd8000f9d67a
 else 0x3ddc000f9d67a))
 else (bif Nat.ble i 8572 then 0x3de0000f9d67a
 else (bif Nat.ble i 8573 then 0x3de4000f9d67a
 else 0x7780000f9c415)))
 else (bif Nat.ble i 8577 then (bif Nat.ble i 8575 then 0x7784000f9c415
 else (bif Nat.ble i 8576 then 0x7788000f9c415
 else 0x778c000f9c415))
 else (bif Nat.ble i 8578 then 0x7790000f9c415
 else (bif Nat.ble i 8579 then 0x7794000f9c415
 else 0x7798000f9c415))))
 else (bif Nat.ble i 8586 then (bif Nat.ble i 8583 then (bif Nat.ble i 8581 then 0x779c000f9c415
 else (bif Nat.ble i 8582 then 0x3e28000f9d67a
 else 0x3e2c000f9d67a))
 else (bif Nat.ble i 8584 then 0x3e30000f9d67a
 else (bif Nat.ble i 8585 then 0x3e34000f9d67a
 else 0x3e3c000f9d67a)))
 else (bif Nat.ble i 8589 then (bif Nat.ble i 8587 then 0x3e40000f9d67a
 else (bif Nat.ble i 8588 then 0x3e44000f9d67a
 else 0x3e48000f9d67a))
 else (bif Nat.ble i 8590 then 0x3e4c000f9d67a
 else (bif Nat.ble i 8591 then 0x3e50000f9d67a
 else 0x4eac000f9c81c))))))

private def hints1632 (i : Nat) : Nat :=
 (bif Nat.ble i 8616 then (bif Nat.ble i 8604 then (bif Nat.ble i 8598 then (bif Nat.ble i 8595 then (bif Nat.ble i 8593 then 0x4ef8000f9c81c
 else (bif Nat.ble i 8594 then 0x4f20000f9c81c
 else 0x4f28000f9c81c))
 else (bif Nat.ble i 8596 then 0x4f4c000f9c81c
 else (bif Nat.ble i 8597 then 0x4f78000f9c81c
 else 0x4f80000f9c81c)))
 else (bif Nat.ble i 8601 then (bif Nat.ble i 8599 then 0x69ac000f9c415
 else (bif Nat.ble i 8600 then 0x69b0000f9c415
 else 0x69b4000f9c415))
 else (bif Nat.ble i 8602 then 0x7c98000f9c415
 else (bif Nat.ble i 8603 then 0x86a00004314d004169700f6531
 else 0x3f6c0000ace07000c406))))
 else (bif Nat.ble i 8610 then (bif Nat.ble i 8607 then (bif Nat.ble i 8605 then 0x3f6c0000ac607000b406
 else (bif Nat.ble i 8606 then 0x3f8a00003e22200efc47
 else 0x63f4000d58115))
 else (bif Nat.ble i 8608 then 0x65ac000f8799d
 else (bif Nat.ble i 8609 then 0x6780000f8899e
 else 0x9c7000047d42008f26e807bc39)))
 else (bif Nat.ble i 8613 then (bif Nat.ble i 8611 then 0x1394000092a6f007c444
 else (bif Nat.ble i 8612 then 0x6390000d70006
 else 0xd8b000002d524005eb18009d01))
 else (bif Nat.ble i 8614 then 0x646c000d809a6
 else (bif Nat.ble i 8615 then 0x869400000a518
 else 0x1f1900033bb68c7c40cf0f8bd9d)))))
 else (bif Nat.ble i 8628 then (bif Nat.ble i 8622 then (bif Nat.ble i 8619 then (bif Nat.ble i 8617 then 0x17b6000064ec4008457d
 else (bif Nat.ble i 8618 then 0x7db400007dc6b
 else 0x3f920000fb624024b4351be90b43ff61586e842a010ec8100fc8f403c71f47cc02c0152c60198b0f6372617c86aa360fbd444))
 else (bif Nat.ble i 8620 then 0xd840006522970ca657c
 else (bif Nat.ble i 8621 then 0x65c4000f8b9a2
 else 0xd1a0006506748c9fcd4)))
 else (bif Nat.ble i 8625 then (bif Nat.ble i 8623 then 0x64f4000fca8d4
 else (bif Nat.ble i 8624 then 0x15a0001fb8026372c0a807f60c0150c321fef0aa43540c4078a37007dc6b
 else 0x1fc900007db120125a1a8df485a1ffb0ac043b20403f23d00f1c7d))
 else (bif Nat.ble i 8626 then 0xa8c000cfe8461fc508e3e2667c0832160cbd999
 else (bif Nat.ble i 8627 then 0x20006b54010d6c001
 else 0x7ca40010d9c00))))
 else (bif Nat.ble i 8634 then (bif Nat.ble i 8631 then (bif Nat.ble i 8629 then 0x7d500010d9c00
 else (bif Nat.ble i 8630 then 0x14400086d01c10da86a
 else 0x2a6c00086d01c10da86a))
 else (bif Nat.ble i 8632 then 0x65200000f31b40016048001c081b608f800cd1b06b880380014051ae000c36bb1ec0146358d6f0041b5b8f435b800c6b540110da86a
 else (bif Nat.ble i 8633 then 0x638c000d871aa
 else 0x8690000d911af)))
 else (bif Nat.ble i 8637 then (bif Nat.ble i 8635 then 0x637c000d57914
 else (bif Nat.ble i 8636 then 0xd92000005aa48005d48
 else 0x35b2000012e0290dc401))
 else (bif Nat.ble i 8638 then 0x35b400001320410dc401
 else (bif Nat.ble i 8639 then 0x3f6e000013e0b8027411219702c009b0307c000810dc401
 else 0x32180007c58d08f8719c))))))

private def hints1680 (i : Nat) : Nat :=
 (bif Nat.ble i 8664 then (bif Nat.ble i 8652 then (bif Nat.ble i 8646 then (bif Nat.ble i 8643 then (bif Nat.ble i 8641 then 0x321a0006c04d30f8b1a1
 else (bif Nat.ble i 8642 then 0x321c0006c3cd58d809a6
 else 0x3e2e0006566d10f8799d))
 else (bif Nat.ble i 8644 then 0x29800065f136350c268014a4510dc401
 else (bif Nat.ble i 8645 then 0xee8001b960643e040c007721490d9c00
 else 0xf3000202d16035242b807964f10dc401)))
 else (bif Nat.ble i 8649 then (bif Nat.ble i 8647 then 0x19b7000362c6b4663cd4033488b02cc918407023c07da588cbc999
 else (bif Nat.ble i 8648 then 0x6910000d8e1ae
 else 0x681000353d34c6a927410d9c00))
 else (bif Nat.ble i 8650 then 0x1bd800002a516005262b90d9c00
 else (bif Nat.ble i 8651 then 0x1bf300002992040556410c9807a21ca8a002e519c052a3200a9c65
 else 0x64c8000f83450))))
 else (bif Nat.ble i 8658 then (bif Nat.ble i 8655 then (bif Nat.ble i 8653 then 0x7c7c000d1eda4
 else (bif Nat.ble i 8654 then 0x28700001b0d83057da6e10c65fc247064824a54d051398e390853815329b066c9590cec28001a963002bac28c82d461903a5a035f5c06522970d685601acf2f60d7c58486ce0010da038
 else 0x6b3800035a960))
 else (bif Nat.ble i 8656 then 0x66fc000d8b1ad
 else (bif Nat.ble i 8657 then 0x66dc000d8b1ad
 else 0xc7600067ee188cfcc28)))
 else (bif Nat.ble i 8661 then (bif Nat.ble i 8659 then 0xcda8001b1b35a3e3e68c692ad70d23da4
 else (bif Nat.ble i 8660 then 0xc6100000b1458034293006c527
 else 0x5f900000ce9f201ad3e86a9a7490dc401))
 else (bif Nat.ble i 8662 then 0x10e70001fc8058372c0a465fa13811954f01dd86438763201900180171ca219f886205690a80baa9a90d9c00
 else (bif Nat.ble i 8663 then 0x15f8000e310c91c862a00707294129e9b8fe504706ec07e091d0b0813850821d4c51fbc05606fb0f02150b202a6cc804a0a9a390853c144a9a8e1c8c71fc906a38422880bce51817d536021e92232fd0c008825a0113d4e01dc8520c820c418fc1390eb42821cdb3e19d850067d0cd0154c0e0341a7c0c5006421309a101689e067113a32f506065e60900f34b021c693803db52886e20090d9c00
 else 0x197c0000c5206018980910ebc0d)))))
 else (bif Nat.ble i 8676 then (bif Nat.ble i 8670 then (bif Nat.ble i 8667 then (bif Nat.ble i 8665 then 0x87600010e8d9921d0b4633796786c58d68cc79a8
 else (bif Nat.ble i 8666 then 0x19d0000d4949c
 else 0x876400066c959))
 else (bif Nat.ble i 8668 then 0xc5400067d20c8cf8c0e
 else (bif Nat.ble i 8669 then 0xcf00006826578d0449d21c8b5243b8668876c460162532
 else 0x62900032f906065e606831281221dd82643a3664663cd40140556)))
 else (bif Nat.ble i 8673 then (bif Nat.ble i 8671 then 0x33e8000d04caf1a0893a051155c8722d48ccb09c
 else (bif Nat.ble i 8672 then 0x205200006bb30c123e598e198c71fc8058372c0a408821380eec321c211680c800c00b8a488171ca219f886205690a886ce0010dc401
 else 0xf8600012166282184c4207c298379852c86e20090d9c00))
 else (bif Nat.ble i 8674 then 0x7c68000cdd5a3
 else (bif Nat.ble i 8675 then 0x41200087840c103e14c0388a623f9411c124e160e42135054da9e14184e070d8640cbf43002faa6c044f5380772148320831063f04e43c10a03408ac815f4af203816210984d00b324790e3c1202d1a660c540640aa607101689e01e696003db52886e20090d9c00
 else 0x6614000f8405e))))
 else (bif Nat.ble i 8682 then (bif Nat.ble i 8679 then (bif Nat.ble i 8677 then 0x18d0000b9e2720c9c148879228829a53c1bf5104030d5b005c62d00a9458
 else (bif Nat.ble i 8678 then 0xf078001641cfe2a818dc548f068dec0570ba2278374214c58b7360a3f60c022a8b0330b17807ca2a0bc566f064e0a237e62046802290152c601385a7426f91906fc42f9055a17149ac6c02ab20848b3190c9807a21e58a02ac59f44d7af48e43137084926806f95400df6b20fde03c043a85640aa31453473e0247cb31c8426c3f8c0b0144ea701c4c471c3318e142854465fa1381b6d4f14bccd238422d01900180dcb03202e292205c728867e218815042902b485405d54d486ce0010dc401
 else 0xac880009291923d2cbac144a638aa3e471597e0839084d41bc01f8a86f03054da9e091d0b070d8640e108a214b2cae29fdba80bea9b00fd42b197e86004412d0089ea70320831063f04e43cd0a05fb7850c1c70b203b12040962840f3261843414d0d022b205990640aaa578cdada31bcc294406823c80b4580104d4c197c33203f152c0aa64f015448d02b0a620c52060189809031200e21e381a43c56786c6cd68d20da41a44b5c347d67c6820d4815ec9f182cde40ce227466464e10efda821dc33405894c886ce0010dc401))
 else (bif Nat.ble i 8680 then 0xcf00006826578d0449d
 else (bif Nat.ble i 8681 then 0x2be8001c8626e38dc32412a2a801c24b706e407e3f8c11c123e16102a8b3043a98a05910647ef01581bec3c08492c8093f4d07f341a82a64c819f886239084d8874ecf8289d4e022d96a046553c65f0cc8e198c7063a0601a0456418a40c011042702aa95e03cd03470845a10168b002e3944055327886e20090d9c00
 else 0xcbe00021d1b320c520606644d410e340d)))
 else (bif Nat.ble i 8685 then (bif Nat.ble i 8683 then 0x21e900005c52440a82148175535
 else (bif Nat.ble i 8684 then 0x21740001b0d7f0493a68144660c72189a82bf550057da6e12523240d766390258c3048e942372c0a47084510fe602c02a186404412d0089ea700f842a06410620c7e09c87ae14068115902aa95e03cd03480b4580154c9e067113a43d527087a0d4842b14d01f8a9605614c4189409031380e21e782619905005f9778819cd3d066911843bd22c56cf0d80b946721cb84c02e9250481efe008e4480a422d40c7811086e20090d9c00
 else 0xc740006606180cbfc27))
 else (bif Nat.ble i 8686 then 0xc5000065f20c0cf941906250240c4e0388772098d2259a1b1b35c43d06a419a4460cc7c8b19b0b3233736a0878ad68f8d1a3
 else (bif Nat.ble i 8687 then 0x314000197c83033e5064189409031380e21dc826439b6688746cc90e85a3
 else 0x18a0000cbe41819f28320c4a048189c0710ee41321d3b32347d66887a0d4833488c198f91643df6a08748cf90f603b))))))

private def hints1728 (i : Nat) : Nat :=
 (bif Nat.ble i 8712 then (bif Nat.ble i 8700 then (bif Nat.ble i 8694 then (bif Nat.ble i 8691 then (bif Nat.ble i 8689 then 0x87c00010f6c3a21eeb3c357d4bc6522970ca55470192ada035f5c00582b48095d6506be2c232a90206572d88caddac
 else (bif Nat.ble i 8690 then 0x5a1000197255c2898a8826653f04c2a7a254160c81485990218902186668079730c0f5e62092de78207c2623f880a81216a6021d42b204e18a2741954123a508feb02c038388e3081c94718852842a164057e9920a9b3201282a68e431501c8429e0a254d486e20090d9c00
 else 0x55040005d61550db546e2a458344b1b04890a6081a008be28ff8304b631983270521bf310204c954c661628810dc641bed0bc29358d80556410916632))
 else (bif Nat.ble i 8692 then 0xca40006622360d00c6d06500bc0c9c1488792288c98050
 else (bif Nat.ble i 8693 then 0x4ee00011621c82f48b702c0c5a1a008a434071b4725c53032785f0251970043515c66162f10dc401
 else 0x588000109224908ab0b42c499684b1b04890a60802fe8b20c9c14887d62890db474)))
 else (bif Nat.ble i 8697 then (bif Nat.ble i 8695 then 0xdec000021b8c8091515c19402f0fff05621e48a202a516004762a10d9c00
 else (bif Nat.ble i 8696 then 0x21f600004cf1b016463a8e55097058b9722d5796c162a538969616
 else 0x210e0002541cd0567f8f0fe202a1fbc07843e70ac87e23390fbc501364be6385824c126e5a901f8902052166079730c81f0988242d4c204e18a091d2842898c185091681fd60580b435440e0e238e310a508542c80afd324153664025054d1c862a0390853c86e20090d9c00))
 else (bif Nat.ble i 8698 then 0x6fb800096445a04f6902057114884450485d113c1ba10a82c3792458b736010d45719858bc22d181c07822990d9c00
 else (bif Nat.ble i 8699 then 0x1bf8001ba10a637d81680ae22a0177458064e0a443f514445bf0a01c046016b7cda25a5858163e9d10d9c00
 else 0x392000374214c2e78b6015c454031aa7209ed4f01938290df988119858a203c3180086e320df685e21fb8ce10a85901326a690270a1048598a40f85300e22988feb047049385843f24d44836fe101c0b10cb92ae0b4b4fc1142478972643059aa7a38962dc70e44a10f94c707050923f920d486ce0010dc401))))
 else (bif Nat.ble i 8706 then (bif Nat.ble i 8703 then (bif Nat.ble i 8701 then 0x2c10001c9717011561680c4e53017f459064e0a443eb144099e3602c8c751caa12e0b172e486e20090db474
 else (bif Nat.ble i 8702 then 0x10c300012a0e6824b79e07f1015021d42b
 else 0x87f40002c54a7))
 else (bif Nat.ble i 8704 then 0x1608000e4b8b81bf50b406272980bba2c032705219858a237da17887fe338e258b721fe98e3085c942898c1850916805a1aa2196655c13329f90290b303cb986388e29481f09882bf4c90485a98390c54081386290fbc500493a6a2741954123a5090dc401
 else (bif Nat.ble i 8705 then 0x6fb800027b48103ed8b405711482e889e0dd0854021a8ae330b17807822990d9c00
 else 0xdfc000dd08531bec0b405711500bba2c032705222018a20701180163e9d10d9c00)))
 else (bif Nat.ble i 8709 then (bif Nat.ble i 8707 then 0x1c90001ba10a6173c5b00ae22a018d53904f6a780c9c1486fcc408cc2c5101e18c004371906fb42f110146708542c8099353432ccab82d2d3f1c4b16e0a2531c72189a90270a1057eaa0090b314711c64903e14c038394a07114c486ce0010dc401
 else (bif Nat.ble i 8708 then 0x144c0001686a890ff5830cb32ae3081c9413329f842a164205216609515340f2e61838083f1c4714a40f84c487ca1a82bf4c90485a98387231c7218a810270c5220092809274d44e832a82474a11fd6058440711c87f02410dc401
 else 0x110200012b0bd005930d00b46998154c0e0628032405a2780772148cbd4181186c8203c9234466b3200f34b001eda9410984d018980690dc401))
 else (bif Nat.ble i 8710 then 0xc5200065f20c0cbcc0d
 else (bif Nat.ble i 8711 then 0x1102800015590402411f83364ac90fa07a1a0b95e43d123068f6d210e45a91243ca6057b27c8770cd08ffdf102b687a05894c81894099103412197e86033796788746cc90e85a31b1635a043d244663cd40140556
 else 0x8818000f88599062502433076788772098116c301a3eb3438602d487a0d48180493)))))
 else (bif Nat.ble i 8724 then (bif Nat.ble i 8718 then (bif Nat.ble i 8715 then (bif Nat.ble i 8713 then 0x440e00033b0a00d5cd2e
 else (bif Nat.ble i 8714 then 0x1fd600009270b00e22238e421351bcc26202bf53c04aaa5910494702a981c10984d080b44f016253201dc85203cd2c007b6a5050613806250260c4c03465fa180cd152f22068243379678670ad910e8d991b1635a331e6a019a445910448c02f394605f54d867fc188171c280341a7c0ce2274087e4e0e108a221d233e060b4dc08825a0113d4e063c0760c7a09c86ce0010dc401
 else 0x66f0000d8b1ad))
 else (bif Nat.ble i 8716 then 0x440c00066cacc83128121b1b35a43b904c692ad70d1f59a
 else (bif Nat.ble i 8717 then 0xe430000513a9c0afb4dc7110638e280c905a194a07e52dc32ccab8fe404804cca7e091f0b081485981e5cc321e12621a045646ae69710dc401
 else 0x95c00074349c90000560258aa403c114c0ec23e83270510bb027834011480c9a9d05d605f1bcc262034f5540646a9809554b220d28e40702c40b32478168d3302a981c10984d03320a00314019202d13c33454bc87d03d0cbd41801e696003db52866fad90cdd5a3062601a36366b4881a090d20da41a44b5c3e276640ad215015ec9f21dc33405894c886ce0010dc401)))
 else (bif Nat.ble i 8721 then (bif Nat.ble i 8719 then 0x2450001bd80ae400415808aa2c00f9454064e0a234011480b7e3210d9c00
 else (bif Nat.ble i 8720 then 0x3a080004968ac29271c40ea6370f0922708492c8296795c127e9a10dbe28
 else 0x250800070a07e3ff815888421a8df385904598aa02a51400ec63e82774721cad19637b01602eb0aa85e916e048b8c82d5396c0c4a4a816f45702a48a634031b45abf36813255319858a22a5b868662236011b46620030c60ca2148193c2f1107c5f0a082d00b4b4e032cc9f8264d57204b142079930c81f0a50242533205518a091f2cc7f181601c24471c6e16e0afb3241532640e431371c8426c436d1d086ce0010dc401))
 else (bif Nat.ble i 8722 then 0x6fc00002c0c5a1a008a4392e298193c2f90f24500251970045516066162f10dc401
 else (bif Nat.ble i 8723 then 0x386000044e89207db1206fa82d0dd08541ff90aa09ef2040e023001d4c6e0bac2aa37e219c2f48b700ff4620264aa633111b068022f816f45702a48a634031b419402f032705222128a2109259013329a10360b3048498a085f31081f0998de61320cb327e07135281686ab8fe30471c4414a09290b0144e63910894e0d022b235734b886ce0010dc401
 else 0x37f00037e01686e8429811545801f28a83f8c11c1938289107c2c1a008a4054b1802eb02f80d3d550191aa6442651c06824c00aac8201208fc43e81e807ee1a0104d4c1a4db48199050018a40c0cf94191b1b35c33454bc079a068f89d9a19b2b5a336168c66ced9042b14d202d160440c66407c61e80fb4b101f8a9605410a40aa64f015853106250240c4e038883a09850a15114bacd2045b2d408caa7811042702e495e0c720c070845a0cfc43102e394405d54d418f81410e943b220cb3e06834f887a0d4819cd3d067113a0cd223066464e0cc7c8b220bb5043da6780906a8110503a0192ada035f5c00582b4894b719012baca0d7c58486ce0010dc401))))
 else (bif Nat.ble i 8730 then (bif Nat.ble i 8727 then (bif Nat.ble i 8725 then 0x21d1000331e6a08818cc833488b06250240223230042609910a008
 else (bif Nat.ble i 8726 then 0xff780001e28dc3e11140662c36013245e1d0d2a6064d4e8170a9c822cc5506510be396632c86e20090d9c00
 else 0x725c000f85450031394c340117c8858290127c95025197004b154807822990dc401))
 else (bif Nat.ble i 8728 then 0x48a00037b015c7ff82b010dc6402b88a805dd16066342f032705222178a2409c314123a5090d9c00
 else (bif Nat.ble i 8729 then 0x6f6c00010e4721f088a033161b009922f0e869530326a740b854e415562c832885f1cb3196437100486da3a10d9c00
 else 0x725c000f85450031394c340117c8864290127c95025197004b1548086a2b90dc401)))
 else (bif Nat.ble i 8733 then (bif Nat.ble i 8731 then 0x1bf8001ba10a637d8168078630015c45402ee8b0331a178193829110d4511c4719207072947f5823910c42c01a093002ab20804823f10d9c00
 else (bif Nat.ble i 8732 then 0x1cfc00003033d006026f90d9c00
 else 0x110d800220534632f506065fa180f88599))
 else (bif Nat.ble i 8734 then 0x10fa0004ab2b301efd8020bc3be144c60c2848b409726430455aa23faa124551e1f901f8901e9848e06ed30c566b820e238c9207c29830e5bcc5f9f7881c1ca50388a6238962dc70e44a0feb047051298e09270b07f081e0dcb02a1c8426a32f50604526f300eec3214bacd22a0fc0c08caa78cd8d991983060443a6784ac2f40164c3402f394629fdba80bea9b066c95919ff06234172bc87a2460171c281a3db48347d6a4287c9c0e108a211ffbe2056d0f48748cf8ac5eeb0305a6e228f7740772148a03e45021e922283b9a008825a0113d4e063c0760c7a09c86e20090d9c00
 else (bif Nat.ble i 8735 then 0x21f40008fd5800440acc3a8c7782898c185091681251cca07ed5447f2424024dc352052166299730c7a653e0c20725151de7010a8590218cbf8264d4d204e142090b31432ccab8de614b207c2980b4b4fc576f2c81c45311c4b16e3fac11c28309c02894c70493858045b0c07ef0158e431351fc206438602d4451eee80ee4291407c8a283b9a008825a0113d4e02c9868296595c0bce51817d536063804e33fe0c486e20090d9c00
 else 0x1e5800207c26240a430c1216a602664b3204e18a19664fc126a5082d0d571fcb06a386028c2850a881c1c4701dd864045b2d408caa78e220a5063a06005930c4144e638113c271fc4068390c5380b22158171ca202b485405d54d4887c14066c9591a0b95e43d123068fad488ffdf102b687a43a467c0c169b90dc401))))))

private def hints1776 (i : Nat) : Nat :=
 (bif Nat.ble i 8760 then (bif Nat.ble i 8748 then (bif Nat.ble i 8742 then (bif Nat.ble i 8739 then (bif Nat.ble i 8737 then 0x12de00015326402becc91c8426c390c4dc86ce0010dc401
 else (bif Nat.ble i 8738 then 0x207c00007974c41216a610290c3204e18a09992cc126a50865993f1fcb06a0b4355c0e0e2390dc401
 else 0xfc800101c0b11c5016e3f901200b324782becc9048f858444223072189b90290b30513a9c06bb30c71106391114a502f3862386028c0776190116cb50232a9e0c740c03408ac811042702e495e3f780a470845a016442b02e394405690a80baa9a8516951063e05044410ec65ea0c0cd8d9901de87822a57c0550f23811c49321ed33c048354088781d0168d33062a03219d85000aa6070921e5302bd93e06834f821309a101689e067113a43b86680b129908c364101e491a2335990079a5810e349c01eda940c4a04c18980690dc401))
 else (bif Nat.ble i 8740 then 0x19b10003e206788818cc9111812
 else (bif Nat.ble i 8741 then 0x2224000331e6a05fab850140556
 else 0x110000220d04e057d2bc70845a0516951203816205c72880ad21501755350241aa0059923c0b46998cbd418063e0500c780e818a80c8f89d9921d287605530380af64f81a0d3e1a3eb3e10984d080b44f033889d21dc33405894c8079a5810e349c01eda940c4a04c18980690dc401)))
 else (bif Nat.ble i 8745 then (bif Nat.ble i 8743 then 0x67fc000179c3102e3850441028c70845110e919f02209680c780ec18f41390dc401
 else (bif Nat.ble i 8744 then 0x103e00003cca9409094cc812c61902a8c504c994209372cc32ccab8fe383505a5a7e070911c712c5b8506138051298e045b0c072189a8e180b50220968044f5380a86190179ca302faa6c0c7009c67fc1890dc401
 else 0x5bd40005041381ec65dc09dd5a05a0f830b55e5b0bd22dc395a32c6fc4338ded87219888d82df5c1c680636817f4591624cb42c399240c4a4a8d0045f1677dda05bd15c5fbb850c1d70b06500bc0c9c1482850a891094510232a9e3866250711052831d03002f38620a2731c089e138e158a31c8629c05c52440b8e51017553522280501a045640826a601554af01e681a0c5006080b4580cf941902a993c05614c42158a6831380e21dc826348f69068facd018049321d233e060b4dc86e20090db474))
 else (bif Nat.ble i 8746 then 0x7c4c000d1f59f
 else (bif Nat.ble i 8747 then 0x88600025595980f7ec0105d9df0a082d0146460c4b9321822a5381fdb0922a8f0fc80ec480f4b24703769862b23bac15f69b903e1331c5019207135280e125b8bf770a183ae163f8c11c70cc4a0e220a504948580a2731c7f081e0dcb02a1c8429c22957980a86190a5965714fedd405f54d886e20090d9c00
 else 0x400400012aa2b0189c521c9714c04a32e007ca2a10dc401))))
 else (bif Nat.ble i 8754 then (bif Nat.ble i 8751 then (bif Nat.ble i 8749 then 0xd0280003268be054d1b474349d0ff786e05c3aa408b315472b4658132553031292a06354e40a9229832805e064e0a44459144812c5081e64c3207c29409094cc86ce0010dc401
 else (bif Nat.ble i 8750 then 0xe1800011522481fac48
 else 0x37e000016062d0189c521c9714c04a32e008aa2c10dc401))
 else (bif Nat.ble i 8752 then 0x681400019345f02e08da3a1a4e86f6c3902e1d5205558b2395a32c0992a98189495031aa7205bd15c19402f0327052222f8a23888294144e638e4314e057da6e38a03240e125b8fe3047048f85840aa2cc88b66291099a4222b862255f7a007ee1a0104d4c01e681a0c5006080b45808a45dd02a085233e50644637290154c9e1187c8205512340ac298842b14d062701c43b904c88aacd0a5d669022d96a2a0fc0c08caa7831d0300d022b2044109c0b92578e108b41408c8a05c524450472b0171ca202eaa6a145a54418f8141114c3b01f187a2b29c100906a8111383a182cde406834f819c44e8cc8c9c19b1b50336168c7c40cf110319901f696203f152c889809066414021e83522fcbbc40ce69e833488c22259160341260055641009047e19300f444391406afa978ca452e194aa8e03255b406beb80a87f1d0160ad2252dc6404aeb2835f161018d9ea0319380655a040ca18e919441a832c16c48854d60c914261f7a88843e36745a632500c44961488c3202a719448730a808f46121cc0ba436700086e20090db474
 else (bif Nat.ble i 8753 then 0x340600019442f832a86d
 else 0xb140006fcc338e238a504f19020afd32472f8548e4315004d599609274d4712c638feb02c058296e06ff11c6fb02d10dc401)))
 else (bif Nat.ble i 8757 then (bif Nat.ble i 8755 then 0x102900004ab966071d30c7ff82b0e5f0cb041a8fc0bf92a46f30a586599570388a620b4b4fc7f58238e258b704938580a2531c72109a829ad4f2232104395429c6f602b8dd08530bac2aa04cf25c094628810dc6401e18c004bb2e40992a9832906c1c971700c9e1786806368189ca602b88a8340117c0bba2c11188520192ada325514064ba3d00c449601538ca023d18486ce0010dc401
 else (bif Nat.ble i 8756 then 0x37220007c1a2810dc401
 else 0x44660000bea9b0cbf43019ff0623e3d678682e578171c281a3db48347d6a4287c9c0e108a221d233e060b4dc07721481104b40227a9c0c780ec18f41390dc401))
 else (bif Nat.ble i 8758 then 0x7c64000cdcda3
 else (bif Nat.ble i 8759 then 0x446a00033b0a00d5cd2e
 else 0xfeb0000493858071111c72109a8de6131015fa9e025552c88dca38506138084c26833454bc6702d9066c9591f1d34643d123068f6d20d1f5a91f1233e43b86680b129910d9c00)))))
 else (bif Nat.ble i 8772 then (bif Nat.ble i 8766 then (bif Nat.ble i 8763 then (bif Nat.ble i 8761 then 0x189400111c413
 else (bif Nat.ble i 8762 then 0x111c80002a981c06834f80bea9b0171c28202d13c0ce227418e4188e108a201e6960438d27007b6a50cbf43001dc85204412d0089ea7031300d063d04e440d04887b61d0f885992236b3c331e6a00a02ab10dc401
 else 0x37b6000139e3902aac591cc919a397c32c7110638e280c904169760bf92a416865281f94b71ffe0fc197255c7f20240255c5604cca7e091f0b081485981e5cc31bcc262035d55804aaa5850a151222628e175855408caa781104270cc828010984d00c52578128c510264aa60c720c070845a0cd152f2038162392e2e0193c2f0cfc43102de8ae05690a80b8e510cdddb202cc91e0627298680636815c4541a008be0c7c0a07c64d1831501922310a443a50ec7c48cf0154c0e02bd93e06834f86906d20d1f59f202d13c0ce22748770cd016253201e6960438d27007b6a50312813062601a437100486da3a10d9c00))
 else (bif Nat.ble i 8764 then 0xf8c80019b0b463e206788818cc911d812
 else (bif Nat.ble i 8765 then 0x88f00010f41a90339a7a0cd223088ea458c914261f7a888325514064ba3d0f8bd9d2230b4401bf2fc87508890dc401
 else 0x1f1d000347b6908770cd10e919f06250260c780ec881a0910f6c3a19bfb46336f66488dacf0d8b9ad)))
 else (bif Nat.ble i 8769 then (bif Nat.ble i 8767 then 0x38c4000150e5182bf4c91c8429e390c54086ce0010dc401
 else (bif Nat.ble i 8768 then 0x42700043c227c6f30a581c45311fd608e09270b088fc9a90d9c00
 else 0xe0200012821a825443f1c8429e390c54086ce0010dc401))
 else (bif Nat.ble i 8770 then 0xf6b8001758dde2e3192c5bd7770dfd0751bef0ce09ed20489049a8c39ef30b9e2780b7b5b034f8b9112055905a194a2fdbc282848a88e4b8b8085429a15662ec0b7a1401c64a601e08a2054903817f2548dec0571ba10a617585540872390baff08021b8c803c31805abf368b7d7070264aa6077d5901416b4032906c064f0bc05dd1600b261a017d5360d192e219f455c680636815c4541a008be06354e4287c9c0e1b094063906238422880b32478168d331a0995e341127488c429015b43d0305a6e32fd0c007721481104b40227a9c0c5006468fad48d1eda4063c0760c7a09c65ea0c0f8919f21ed8743e2166486e20090d9c00
 else (bif Nat.ble i 8771 then 0x7c78000d1eda4
 else 0x6910000d8e9ae))))
 else (bif Nat.ble i 8778 then (bif Nat.ble i 8775 then (bif Nat.ble i 8773 then 0x2790001bea10215662ec0dfe2d00f045105fc952374214c2eb0aa80f0c600264aa60c9e1780b7a2b8d00c6d02b88a8340117c88c42910d9c00
 else (bif Nat.ble i 8774 then 0x42700043c227c6f30a590d9c00
 else 0x178a0003da89bc6fac408b20e7f1695e762d19c805ade338b57c5e1bd80ae42549b458b736011545812d0c2c05bf1905c4b258912623064e0a2340e17c19543690d9c00))
 else (bif Nat.ble i 8776 then 0xd5c000dec0641ba10c0045516007822990d9c00
 else (bif Nat.ble i 8777 then 0x3dba0005c3b9e016fc5f1be50c805c11c82acc36820aca91ffe0fc2f159bc13ca5d89d84561bea102392e2e00dfe2d01c64a61fef0a6046d1985abf368115c7301e28dc331a178663036112445102de8ae05951540ae22a11238521c3318e070525080e04f901a88d1251cca07e52c47f20240c3ff2613ae858143a60c2820b41063a670388a7023659dc86da3a10dc401
 else 0x401a000123238817046d1be50e405bf19078502f8aa063714a3c6c173c4f00d663e8bc566f05bdad837d4204725c5c01bfc5a038c94c3fde14c54b70d011b46616afcda04571cc078a370cc685e198c0d844911440b7a2b816545502b88a806354e486da3a10dc401)))
 else (bif Nat.ble i 8781 then (bif Nat.ble i 8779 then 0x1bf700006b3204078a3601c0c75200b0fa3ff01b8122a2b0b544601bd80ae425296c08aa2c00f045312d0c2c05971880b7e320b8964b1224c4605751bc0b823903270511a070be0caa1b4892a290fe402c0d3e2e407ed120492b2991235591bcc29644934c48914d20fec047135ebd2094f0fc4da2f98ab167d1c8426c390c4dc86ce0010dc401
 else (bif Nat.ble i 8780 then 0x6fa800027bc8105828b4178a554725c5c0b8946d038c94c3c2292c7fbc298a96e1a16afcda04e155052431380f146e198d0bc33181b0892228816f45702ca8aa057115086e20090dbe28
 else 0x9ee0002ea4aa8df588104d9ad82d6f19c5abe2f0dec057212a4da25a18580b7e3210d9c00))
 else (bif Nat.ble i 8782 then 0x1944001126c5f
 else (bif Nat.ble i 8783 then 0x11270000258aa404551605c4b258912623064e0a20caa1b48932290aa3e471fd807e070511c70cc4a0289cc70d3e2b20a1b5c82820b40c3953821815e6406a2344ce7800928e6503f29622525bfc7f50248fe4048049485844965385fb785042a14d093516e077d590168652868c9710cfa2ae34112748912d481724af1c21168229379852eb34811954f035b94403b909c0a8207031c8301fbc052145a54467e218816442b02b485405c52440baa9a80ef43c1152be0048354018f814031e03a21d2876448767c4b8721816648f132fdce05a34cc18a00c8cbd41819b0b3233756b47c64d1912119e084c268405a2788770cd09456e602c4a642335990079a5800f6d4a203c1200c4a04c18980690dc401
 else 0xf8c80019b0b463e206788818cc9127812))))))

private def hints1824 (i : Nat) : Nat :=
 (bif Nat.ble i 8808 then (bif Nat.ble i 8796 then (bif Nat.ble i 8790 then (bif Nat.ble i 8787 then (bif Nat.ble i 8785 then 0x11280000cc82802fcbbc40ce69e833488c1991938331f22c88fad40d5f52f192a8a0325d1e8648a130fbd4441948a5c329551c657ad10caed9d1961b6236246b05af3400a64e7c015999000ab2fc64d4d380924c4223d18030edc300a42ac10dc401
 else (bif Nat.ble i 8786 then 0xcf80006826578d0449d
 else 0xf8c80019bab463e246788910d68d1f59f))
 else (bif Nat.ble i 8788 then 0x1006800048c8e205c11b40d663e8df28721bea1022d551900dfe2d0f0825b1fef0a62a5b86808da330b88e4b1490c4e04571cc078a370cc685e198c0d844911440b7a2b816545502b88a8436d1d086df1410dc401
 else (bif Nat.ble i 8789 then 0x37ee000078a3601c0c751ff80dc03c318076c82f096fe331236c6417525545e233781acc8105bdad840161f4725c5c024545604d394c37b015c0962a9011545801e08a625a18580b2e31016fc6416b0cda05751bc0b8239032705106510be0caa1b48952290fe402c1306cf207ed12034b0b9103e14c1bcc2960afb5000e22988e368c91fd808e297195c150a518253c3f1c8426c390c4dc86e20090d9c00
 else 0x75800009625fd1306cf224237f081f0a60de614b0388a622bd19ac86e20090d9c00)))
 else (bif Nat.ble i 8793 then (bif Nat.ble i 8791 then 0xbc400020010fa3da69bc5ad2318b4a73b1643cfe05bf17c7845368ff78531be80b237b019054b70d011b46601e18c02e2392c5243138115c7301e28dc0a311605a3f900cc685e198c0d8392e2988922288b1766c031497005bd15c0b2a2a815c45421b7c50437100486da3a10d9c00
 else (bif Nat.ble i 8792 then 0x7b70000b86f3c01e18bc3ff0180078a37054f06c1788cde075b2ec14be54900587d1bf0104095715857aa2d0e4b8b804d394c37b015c08aa2c00f045302cb8c405bf1905ac336815d46f064e0a20ca217c195436912bc521e954d630fdc9851df9b8e3a0c908542c810c65fc61ea5b8c3cd4d1c301463d30c3052ff34824dcb514ffdd42b19bac7f2c1a8fec03f225688e28699ec144e63912a94e05a094a2fcfbc41e5c598504138202d160099128451cb8e0282d68035b93c19d64f87084510c376f30347a7e283d9a00b925a09276650d192e20cfc2bc86e20090d9c00
 else 0x682c000d4a0af))
 else (bif Nat.ble i 8794 then 0x44b00000776190a83f030232a9e03b909c0a82070e1d89406390603f780a428b4a88168d3319f8862254b77c0b221588fadde02b485405d54d4077a1e0aa1e4702389262b29c100906a80314019063e0500c780e865ea0c10e943b19b0b32448767c7c64d190dc401
 else (bif Nat.ble i 8795 then 0x1fd6000070911c123e1610168b01c2116807192780a92070269ca202de850374214c24905b8dec057021b8c803c3180725c5302d04a502ee8b00c9e1780c525c015c4540a1f2700c720c468022f91188520305a6e32fd0c007721483cb8b31a3db480c780ec18f4138cbd4181f1233e43db0e87c42cc912d59e04c894219d64f80d1e9f833f0af225993a19b2564894a461129da9084c26843b86680b129900f6d4a06250260c4c03486e20090d9c00
 else 0xf8c80019b0b463e206788818cc912d812))))
 else (bif Nat.ble i 8802 then (bif Nat.ble i 8799 then (bif Nat.ble i 8797 then 0x225c000357d4bc64aa280c9747a192284c3ef51106522970ca5547195eb4432bb6746586d88d891ac17eae1405015585af34000accc8005597e24b39e064d4d3833e88b21da180352527089465710dc401
 else (bif Nat.ble i 8798 then 0x44ba0005c039080c956d01afae002c15a404aeb2835f161
 else 0x19b00003e3268c7c40cf0f8bd9d))
 else (bif Nat.ble i 8800 then 0xcd2000663e4590ed0ae00df97e43a84448746d40c9acc01956b5832ab69c897cd1110319906250240223230042609912f008
 else (bif Nat.ble i 8801 then 0x84800062502635ca02003ca091130005
 else 0x44c20005a6325002c516190022a353d34c8756740c23f4000d4b18012f604620ba0806e58d00c6b122b45ce402bac28c835601905a8c32074b40172be10e797b190fb60321701c6c3cd58067d0f12e9ca8011b28055372c0b8de5c18f434c01792a00292520a52e460156924246f9086a1c4d0090c8e065f114436a1a886d01c10dc401)))
 else (bif Nat.ble i 8805 then (bif Nat.ble i 8803 then 0x2fac0000d54f801b29f2035338c06c6720ca18e919441a800b145864008a90d9c00
 else (bif Nat.ble i 8804 then 0x4f900018d63e071e878019f4eb04faa0c18003e42ff88710dc401
 else 0x6aac0006260eb033fa0244c843c7074488171ca2063e050333340066627510e943b19bab5a448767c7c64d190d9c00))
 else (bif Nat.ble i 8806 then 0xfeb000048e858070711c7074510dd809e04d292205bd0a00e2e46815240e1bd80ae374214c240c52810dc6401e18c03924254166a4a0177458064f0bc06272980ae22a050f9380639062340117c88c4290182d37197e86003b90a468f6d2031e03b063d04e3e2467c87b61d10d9c00
 else (bif Nat.ble i 8807 then 0x898c000d4f4d3
 else 0x4f100037d42042a205482c0c5a05f793039242982eb0aa82d54950264aa63a00428892228832785e03179e805bd15c0ae22a0d0045f22310a434856906848d706358eb03b39f040e63b00a127501da5020c001f217fc43886ce0010dc401)))))
 else (bif Nat.ble i 8820 then (bif Nat.ble i 8814 then (bif Nat.ble i 8811 then (bif Nat.ble i 8809 then 0x30dc000d544ea
 else (bif Nat.ble i 8810 then 0x6820000d4689d
 else 0x3bd800226694209852408996cf066293d1a0b95e06834f819a04e913548c028b9ca181435466464e0cc7c8b))
 else (bif Nat.ble i 8812 then 0x2268000383a28824305281ad49101dc84e0b372507ef014831c8300a2d2a205910ac67e21880ef43c0241aa00c7c0a018f01d10e943b1a3fb3e34246b831ac7581d9cf81bb011a19ae5580a168780f2c9e0288aae0cfa27086ce0010dc401
 else (bif Nat.ble i 8813 then 0xcc70001a8a13844d822c07a67501a24e520731d8183c35807aa810d05c9d1a0991844d240019c8579135cae01aca4a036949801628a80d4ce301b19c8354134c650c8b03428d400de9f601ad3e86a9a748048cee00c09ec01513c8899c741129da9084c2680c500648770cd0162532197a830357d4bc189409831300d1948a5c036f5c4652aa380c956d01afae00257594881a09111f5a806be2c244bf66464aa280c9747a192284c3ef5110641ab00cac408195eb4432bb6746586d8806fd110055980321f6c06c48d60c7b8bf1b0f356437100486d43510da038
 else 0x75fc000a1e68f11b9d1622a179853c75d88fcdde127ed6e387431c8100618e1b0c8203c1880b4129413225082c8c9404b992019c04f86fe83a900687105f7aac09e12040eae3e8e5689805c19963a0042816c27a0a27eba11ced6c18003e42ff88710dc401)))
 else (bif Nat.ble i 8817 then (bif Nat.ble i 8815 then 0x21500001e7d642241a9a40e63b035d0ba828953503caa0405353a8712c6390290c30d622b60b472dc132e598d094eb1a13a0213263781fb06d03480d6028b9aa44dc3941846ae10dc401
 else (bif Nat.ble i 8816 then 0x6900003333354684a6b0d55900
 else 0x358800014f55c0610ab60d3040031307d91384eb02849d4066f40430007c85ff10e))
 else (bif Nat.ble i 8818 then 0x6a500035513a80a7a8006b115c0610ab618983ec684a758d09d0106901ac051735489c4729137d11
 else (bif Nat.ble i 8819 then 0x3fac0000e1e23824942c09ab2120ffc41416a27982684ef0d5b28406a750c71e8830352901207320409ad3c00c5e7581c7cec1d001e835513a816c6850142d00227221e37b015c72a84b8dd08530bac2aa04a114408723901344a801e28dc043719009765c80f0c600264aa639242980b8a14017745802c986805f54d83370ac832906c064f0bc06252540ae22a0cdfdad0a1f270383a24418e4188d04caf1a0893a34031b468022f91188521f1d346056d0f40c169b810fca2197e860228f77407721481104b40227a9c347d6a468f6d20d1fdae063c0760c7a09c0aa2070f8919f21ed87419905006ec046911b59e0339a7a03cb2786644d4014455706691180cd827086e20090d9c00
 else 0xdd800001e593c03c92346a284e10d9c00))))
 else (bif Nat.ble i 8826 then (bif Nat.ble i 8823 then (bif Nat.ble i 8821 then 0x3fac0000e0a238246c2c1c36128407824005666400924c4
 else (bif Nat.ble i 8822 then 0x7f580001c2c47049085840e435c26a86f0e3c8db07fd1b4044941807aa8101814dd02ce9b20d364001a5c6b10dc401
 else 0x1cad0000b7f32c17ce4c0e7f8df0b4a1c418963980c6285019acd6069a20217d638c09ae708cccd00028b9ca050739089d86a80d54f801b29f2327b35086e20090d9c00))
 else (bif Nat.ble i 8824 then 0x1a9f0000d0a35089de7490dc401
 else (bif Nat.ble i 8825 then 0x44f000001628b006c5270093a36018548c02aa8f9133dac190022a353d34c86d43510da038
 else 0x1a70000d544ea)))
 else (bif Nat.ble i 8829 then (bif Nat.ble i 8827 then 0x1fd600009230b00e1a2383ff8ef09ac1e6012746c02aa8f90da038
 else (bif Nat.ble i 8828 then 0x69000044f7454684a6b034c8eb1c7a1e040e63b0666e750ccccd50224a0c03d540889e88010dc401
 else 0x11398001948a5c329551c3098730cb0db101aca4a036949805768f009451a0058a2a327e6b089f08b00d4ce301b19c802b5370534b480931e8c01259b0354134c1a146a006b4fa00e9b20354d3a402467700604f600a89e4437100486d43510da038))
 else (bif Nat.ble i 8830 then 0x113c8001b1535644fb3a089d6600128451084c2683924298668a97817142806520d8062525466fed68ce05b21c1d12234132bc68063691188521f1d346043f28865fa1800ee4291a3eb52347b69068fed7031e03b063d04e05510387c48cf90f6c3a1bb011a446d67807964f0cc89a806691180cd827089d245831401921dc33405894c8079a580cbd41801eda940c4a04c1898069103412192284c3ef5110897ecc8c95450192e8f43e2f67486ce0010dc401
 else (bif Nat.ble i 8831 then 0x397600006824c00d0ca9
 else 0x1c9200002fb29805f24a90d9c00))))))

private def hints1872 (i : Nat) : Nat :=
 (bif Nat.ble i 8856 then (bif Nat.ble i 8844 then (bif Nat.ble i 8838 then (bif Nat.ble i 8835 then (bif Nat.ble i 8833 then 0x6ffc000aa548303ef8ea3c2091c7f20240b8ae4b048c858401a1c40b82368ffd06f1be50e405971880b7e320e5b05f1cbb13009e32a40d663e8a96e1a02368cc292189c08ae398b8ee5c01e28dc05951540ae22a0df5081198d0bc33181b019382902c0c5a04d38ae04a114486da3a10dbe28
 else (bif Nat.ble i 8834 then 0x802800024c47112f08fe3f960d484a52a01c0c471722cb837ee1d4078a360df28731ff80dc046d1980786300e5d8a91cb00bc07572600d6640896861602cb8c405bf1905c4b25891262302ba8de05c11c8802c3e832885f06550da071714c12a62b01894521c9212a450329870f0528cfc43121d2876448767c7c64d18dcb029154fcb043da678077619031e83a063a06005c7274087e138e0e8a202b485405c524486da3a10d9c00
 else 0x44ea00065fa180e0e8912243b3c043f28807721490e919f063804e0c7c0ec8a0a14101e090018b99802b332004926210d9c00))
 else (bif Nat.ble i 8836 then 0x1e4000204018640e435c30d8730262ca101eaa0406893941ff46d034d90006971ac08f73640a0e6a90dc401
 else (bif Nat.ble i 8837 then 0xdf500004f39020b0716873fc6f8e3c8db09b91bc16943880c62850174506023c9ba04d73841a7c80834b8d503359ac17d638c8a127200d54f801b29f2327b35086e20090d9c00
 else 0x1a9f0000d0a3508a167490dc401)))
 else (bif Nat.ble i 8841 then (bif Nat.ble i 8839 then 0x450c00001628b006c5270093a36018548c02aa8f9133dac190022a353d34c86d43510da038
 else (bif Nat.ble i 8840 then 0x37d400013d64082c2c5a0b4d21a1378424030a91805551f069022a38f44187400850d0ad011a129ac06bd3c00e3e7a034c8eb20731d833373a866666a80f5502227a200436a1a886d01c10dc401
 else 0x1a600011384eb))
 else (bif Nat.ble i 8842 then 0x207c0005bdf7709f7e18
 else (bif Nat.ble i 8843 then 0x6700001784a7c0b375587ad92e8b62e801c331282dabaa47430858289cc71bd80c845153d42860a70a4360c051c8b02a09ba8153e9b10d9c00
 else 0x387800011465282a5cc81fd4092390641c123a161145cf12040142079530c5ea35590399020b9e27844d24440d7a7602e356c1692e4028e9c701456b40c08ead060f9f63131abc74007a06ba1751c7a1e01ab65080c62850d0aceb02e8a0c06a750c8a2480811e4dd026b9c20d4c3546aa27510dc401))))
 else (bif Nat.ble i 8850 then (bif Nat.ble i 8847 then (bif Nat.ble i 8845 then 0x6fa80002c2c5a04f590213744242d2c8682d4cf306039ee1ac456c71e8830e8010a1a129d634274040d7a7801c7cf406901ac40e63b066666a80f5502029eab845184006522970ca55471961b623047b685b9f6b002c515193f358451045806327000ad4dc1aa09a60d0a350035a7d0074d901aa69d201233b803027b00544f222871d0142854408caa7810fc270cc8280374214c2eb0aa812845106390603f780a47074510cd152f1b1a35603c31800992a98e490a619f886205910ac0b8a488a2eee902eaa6a03bd0f066eed90cdd5ad0cdc2b20ca41b0193c2f09f160b02de8ae06252540ae22a0b3beed031aa720c7c0a018f01d0f8c9a302cd93a34031b468022f911885221d28763e2467880e0500d20da41a44b5c347d67c0afa588d049a9067215e45073000aa2070dd808d12e1c86059923c0ce69e80f2c9e0288aae0c5006419a446033609c21dc33432f506089d2458312813062601a440d048648a130fbd444227e95c44bf66464ba3d0f8bd9d21b8802436a1a886d01c10d9c00
 else (bif Nat.ble i 8846 then 0xe5680005c399644911447434a9016f457031292a05711500c6a9c90d9c00
 else 0x1708000e5a0cb1d0d27204a12980962a90327051228e8a4372c0a4177aa980eec320cdc2b20c740c00b8e4e810fc271c1d14405690a80b8a4890d9c00))
 else (bif Nat.ble i 8848 then 0x395a00009622882e1ccb1d0d2a406252540c6a9c90d9c00
 else (bif Nat.ble i 8849 then 0x2e10001cb41963a1a4e4094253012c552064e0a24521148177aa9866e1591a0893a347d6a48748cf831f03b228f8500bbb4e83320a0019cd3d0288aae0cd223019b04e10ee19a22749160c4a04c18980690d9c00
 else 0x2e10001cb41963a1a4e4094253012c552064e0a24521148177aa9866e15902a993a37602780aa246831380e21dc826445566817769d0d049a90cc82800ce42bc0ce69e8cc8cae0288aae0cd223019b04e10d9c00)))
 else (bif Nat.ble i 8853 then (bif Nat.ble i 8851 then 0x198e00035142708a48458cd8da81f1033c440c6648a440900c5cc01abea5e44fe33006824c00d0ca9194aa8e32450987dea220c9807a195fb6232b56748a34d110dc401
 else (bif Nat.ble i 8852 then 0x8a4c0000dbd711700e4203255b406beb80a87f1d0160ad235a158004aeb2835f161
 else 0x66e0000225274044646114a008))
 else (bif Nat.ble i 8854 then 0x452a00063da5f9136da6
 else (bif Nat.ble i 8855 then 0x6544000d72808
 else 0x8a58000d5c52d)))))
 else (bif Nat.ble i 8868 then (bif Nat.ble i 8862 then (bif Nat.ble i 8859 then (bif Nat.ble i 8857 then 0x37b0000146a2c026f4641cbb198387832070cc638e568cb046e95208a3294166e4a02fbc9820090fe3fa812432e4ab0255456048e85809914f881005081e5cc3207c26232914b86586d88c9f9ac228822c354134c1a146a0d534e900919dc01813d802a27911438e80bc52aa34031b46c68d5901c0a01a41b4834896b80afa5881a3d3f1a09352199050021309a0516951067215e33454bc67e21890e943b199195c33776c866ead69121d9f2236b50372c0a487b4cf00eec32063d0740c740c0087e138e0e8a202de8ae05910ac0ad215017149121b3800437100486d43510da038
 else (bif Nat.ble i 8858 then 0x7f58000249c2c038888e390c4d481f0988ca452e1961b62327e6b089f08b0d504d306851a8354d3a402467700544f222791d014184e021309a0d8a9ab19a2a5e337f6b46702d90cc89a8067215c32fd0c087b61d0d04caf1a018da448767868fad48d1eda41a3fb5c03b90a4089ea7017d53621d233e060b4dc18e013831d831063e07645330a06e84298cc41a301e18c00ca61b019402f0128451031393a39242980b2a2a818949502b88a8437100486d01c10d9c00
 else 0x1991000446d6a019c8570f8919e1a0995e347b67c6906d491189a4229a8a445073000aa2070dd808d12e1c86059923c0b4699819cd3d01e593c051155c18a00c833488c066c13843b86680b12990cbd418227491603db528189409831300d220682432450987dea22112fd99192e8f43e2f67486ce0010dc401))
 else (bif Nat.ble i 8860 then 0x2550001ffe0ac40802840942288189c9d1c9214c06252540ae22a10d9c00
 else (bif Nat.ble i 8861 then 0x45b80002b68760b2d1d47f101e850e93802c986809b560c6fc0188dec057044e8b4046b16408aa2c0fea049063d0740c740c0123a16010fc271c1d14405bf1900b2215815a42a02e292205d54d486da3a10d9c00
 else 0x287c00011ac3a0388a7037b61647f582382764720493858390c4d4086a2b80ee4290227a9c060b4dc18e013831f03b229d85003fb0607fbc2a85dc18703a78dc065f1b4743c9d82e15392040142396832c86e20090db474)))
 else (bif Nat.ble i 8865 then (bif Nat.ble i 8863 then 0x383a0000b8e510171491063e05043a50ec68facf8d041a9229e13a04a12980962a900f0453064e0a20ca217c8a722901e5cc30cc828010984d007b297903e13102d1a660c540640aa2070dd808d0339a7a03cb27819a446033609c21dc33405894c889d24580f6d4a06250260c4c03486ce0010dc401
 else (bif Nat.ble i 8864 then 0x34f00002db58c05c3ab2176261c743ca910dc401
 else 0x1fc6000070711c123a160e1e0a520421420a353200fee620dec0581ba10a805bf1900a963010d9c00))
 else (bif Nat.ble i 8866 then 0xefc00069e18c085d2fe2d0756413229a0f63b060cb927c2d6f9b45fbb8502cdd561c4516e3866250137a6390210a11bd80c807f7310146a2c0dd08541c3c19007011800e0e5290d9c00
 else (bif Nat.ble i 8867 then 0xa0c00034f0c6050e9831683ab20b414e07b1d83065c93e16b4cda2fdbc28130eab10260b3203b120072f30c71b4528dd0860051a9900afb3240fee2a0dec0581c8626e4084310122e32024a54e048e9423f8c0b08a8a238df886720030c6454317c86ce0010dc401
 else 0x3d8e0005a03830b5a66d1bf50b440982cc0e023381cbcc3))))
 else (bif Nat.ble i 8874 then (bif Nat.ble i 8871 then (bif Nat.ble i 8869 then 0xded80015608b207a51c87a7d3e8ffc06f1849e802b3fc780ea637042e97f08492c809914d081085081fdcc41ba10a84549180576f2c865c93e1fc608e2fddc28166eab0245c2c1c33128400618c137a638d0045f1bd80c83f840f06e58150d23da402ee8b005430c867e0cf91518310a2d2a2437100486da3a10d9c00
 else (bif Nat.ble i 8870 then 0x1cc000025ec7103648dc2c51158810850842e9341be80e63c129680fee6201b7d7f051a8b0290b8306e842a052a1841c3c19007011808a8aa881c1ca51bf10ce3f8c11c0bd2188d0045f04948583f840c870c05a8d23da41c8629c2a458340bfa2c815143c1544c8e060124c8748cf8182d3722a50762a5b86808da33011cca4154fcb003e30f407ee1a011954f063d0740c740c0087e138e0e8a202e496805bd15c0a8214817149102eaa6a436d1d086ce0010dc401
 else 0x22ac0002c0c5a05968ea3874294287c9c02894c70239874390c4d470c052010fca20227a9c05e92d40bfa2c81804930305a6e0c7009c18ec18831f03b22a685017a45b80cbe36915013b19888d803fd1885beb838e568cb06500bc04a11447248530b1766c02a48a62c399240c4a4a8b3beed031aa72436d1d086e20090d9c00))
 else (bif Nat.ble i 8872 then 0x80ec0001c74c304a9920396832c72484a8dd085320020ac04a129807ca2a0152c60064e0a20ca217c8a9e290154c9d01e581a10d053418a00c0dd809e19f283205552c00aa2468158531062701c43b904c88aacd0b7b6ee186ede6068f4fc6824d48664140067215e2fcbbc40ce69e8cc8cae0288aae0cd223019b04e10d9c00
 else (bif Nat.ble i 8873 then 0x331c0006a284e115408b19a2a5e33636a066ced90cd85a31f1033c440c6648a7c0900c5cc0227f198034126005564100d0ca901208fc32914b8648a130fbd44419300f432bf6c4656ace914d9a2183ee4a036f5c406beb800b05691ad0ac002575941af8b090dc401
 else 0x66e00002252740446461154808)))
 else (bif Nat.ble i 8877 then (bif Nat.ble i 8875 then 0x643c000d879ab
 else (bif Nat.ble i 8876 then 0xbc500009ef5546806368df50811a41b480b0f1686824d48516951067215e43a50ec6646571121d9f2236b5043da67818f41d0113c271c8629c05bd15c0baa9a90dc401
 else 0x1c40001fd608e143e4e0124e1610f6c3a1c8626a44876780772148113d4e21d233e0c7009c18f81d90dc401))
 else (bif Nat.ble i 8878 then 0x8ab00011244511d0f2a405bd15c0ae22a018d53922310a434836906824d483390af199195c446d6a06e581490f699e01dd8640c7a0e818e8180113c271c8629c05690a80baa9a9156828228398037602344b872180f2c9e02b081c10be4d018a00c833488c066c13840f84c48770cd0cbd418227491603db528189409831300d220682432450987dea22112fd991f17b3a326168886e20090d9c00
 else (bif Nat.ble i 8879 then 0xd1f00021d233e43b866818f01d831281321ed874440d04866e6cf0cda5991b0535034126a46620d186810af22a00d80b8756472b465832805e031393a04b11447248530e87952031292a06354e486ce0010dc401
 else 0x7f2000024a42c01dc84e390c5387ef014894944802c885605690a80baa9a80ef43c0a2d2a20c7c0a018f01d10e943b1a3db3e42bebfc680cd209126230bb80da10c653416bac381dc57f16ffe0e1a4662c343cac90dc401))))))

private def hints1920 (i : Nat) : Nat :=
 (bif Nat.ble i 8904 then (bif Nat.ble i 8892 then (bif Nat.ble i 8886 then (bif Nat.ble i 8883 then (bif Nat.ble i 8881 then 0x1c1d00005c72880b8a48831f02821d2876347d67c6820d490d9c00
 else (bif Nat.ble i 8882 then 0x22b000025a18580ac20703140191bb011a40f84c465ea0c00f2c9e01eda940c4c034881a090f89d991a3db3e34066902ee03682d75870d233160b8550072d0659158c9d21dc3342515b9886ce0010dc401
 else 0x1c7000203b186396832c12a6480154c9d01ed81a374214c80082b0dd809e207c29403e51500a9630015448d02b0a620c4a048189c0711594131c9212a3a1e4e4094253012c55216f2ddc0c9c14419442f9157c520288aae0cd827086ce0010dc401))
 else (bif Nat.ble i 8884 then 0x34100019724f80a22ab8d4709d0280aac35142708acc45819cd3d
 else (bif Nat.ble i 8885 then 0xcd88001f1033c440c6641898090cc71a8227481a351427019a445915a48c
 else 0x22b500032450987dea2200c5cc0195ab3a44fe33006824c00d0ca901208fc325c6888ab83d10dc401)))
 else (bif Nat.ble i 8889 then (bif Nat.ble i 8887 then 0x66e0000225274044646115b008
 else (bif Nat.ble i 8888 then 0x22b7000036f5c406beb80360161132cdce01294cc03669f802cd2e1750dde01874ec02ae9b8d6052f22aa25a31ed2fc8aaed30c829b01875e1801b55604cd7800baef0800c4aa801595400256a6002d547229828c452f0148a02280b4c64a018892c294b918055a49091be42193334e024323886d43510da038
 else 0x114180001e491605510386ec04680f2c9e066a13825c390c8ac64e831401921dc33432f5060189409831300d220682432450987dea22112fd99192e8f43e2f67486ce0010dc401))
 else (bif Nat.ble i 8890 then 0x8a780000f0453025094c04b1548193828914e45203cb98640f84c40b4699831501902a881c376023407964f00f6d4a084c2680c4c03486e20090d9c00
 else (bif Nat.ble i 8891 then 0x39b400017c66682ffcbb1d0f27619ce4fc170a9c82d758b0ba2278397032c72484a85dc18719868d8330b178094253012c552064e0a234071b46802290cc8cae1a0995e361369066c2d18cd8da8222ab523e206788818cc915d01221dc33405894c886e20090d9c00
 else 0x3f8c000123a16010fc27038388e383a288710452815042902e29220b3725028b4a8831f0280cb02ac43a50ec0d1e9f8d23d9f1a0e15e36126a486ce0010dc401))))
 else (bif Nat.ble i 8898 then (bif Nat.ble i 8895 then (bif Nat.ble i 8893 then 0x40760000e3a618254c901ba10a6400415872e0658e4909501f28a804a12981938288d0045222bcb4833636a00796068f8819e1bb013c440c6640a9630015448d20421420c4a048189c0710d9c00
 else (bif Nat.ble i 8894 then 0x3820003f9611c70f44a024b435036286406bb31c7ef0148dec0581ba10a63ffc1588a7061816442b19f886205bf1900b7a2b817149101de87803c3180881a09031f028063c0740ca01787c4ecc90e943b02508a2347b67c7248530d001a402b88a8062525486e20090d9c00
 else 0x42480004c8a68075359033809f039806e0bd22dc098755812e638819546d0792120392c25c66223601554b003149700ca0178683857825545602508a236126a47248530d001a402a48a6062525486e20090d9c00))
 else (bif Nat.ble i 8896 then 0x22be000055103818a00c8dd808d197a83003cb27818980691034121f13b32347b67c6800d210d9c00
 else (bif Nat.ble i 8897 then 0x80000001d5c7d02a881c376023412a62b00f045301e593c407824018980690d9c00
 else 0x3f84000077a1e00f8c3d01fb86803bb0c818f41d031d030)))
 else (bif Nat.ble i 8901 then (bif Nat.ble i 8899 then 0x3306000077a1d00eec301fbc078372c0c807ea1580ee42901f0854458409c217c0c0264534204814209532400b46999002056062a03207611f40ac2070de613101e08a603db52886e20090d9c00
 else (bif Nat.ble i 8900 then 0x1fc400003e30f407ee1a016442b02b48540c7a0e818e818031c028
 else 0x1fc200005430c80b261a015143c02b687a0c760c418f81d81714281c1d122043f2888b101390d9c00))
 else (bif Nat.ble i 8902 then 0xb4000028749c0e1e0a504dab0605430c46f602b8dcb032022a8b005410a40b7e32015a42a02eaa6a0c740c018e01410d9c00
 else (bif Nat.ble i 8903 then 0x7ec0005060301fc20680b0d4e00a8619017d53602a2878056d0f46fb82d031d831063e07609e12040b8a140e0e891021a8ae043f2888b18138e8693904b8aa610d05348b160c8ffe86303b18fa37985280826a60152c6002b0a620c520601890071161c0d0bb830e17444f0680e368cc2c5e1a3db48336168c7c4ccf8f8819e01f28a8440c66407e2a591608120cae27c0bef5582ea4aa82d6d6c1c9212a04a12980962a9032705122c08a443b86680b129910d9c00
 else 0x17a40000caa3682f356e1c9612e33111b00c525c032805e1a0e15e04a11446c24d48e490a61a00348062525486e20090d9c00)))))
 else (bif Nat.ble i 8916 then (bif Nat.ble i 8910 then (bif Nat.ble i 8907 then (bif Nat.ble i 8905 then 0x37600000aa64f015448d062701c43b904c8ac6cd10d9c00
 else (bif Nat.ble i 8906 then 0x8b000010ee19a
 else 0x90400115e950063c074099b560874a1d915f8b31a47b3e45915c06c24d48cc8cae19b0b4633636a00796068f8819e085629a37602788818cc80fc54b02a891a05614c48108508312812062701c459504c6800d210d9c00))
 else (bif Nat.ble i 8908 then 0x2c00001bf00b4387a2500b2618826acc71fc206837b015c077a1e00f8c3d022a8b003bb0c80b7e320171491063d0740c740c018e01410d9c00
 else (bif Nat.ble i 8909 then 0x1600000df705a1c3612809e12040b8a1400eec301c1d122372c0c8086a2b810fca201dc85203e10a88b3013831501902b081c37984c407b6a510d9c00
 else 0x1990000170aa01163d701d0d272097d55012e2a9839e07120070c6095315880ec4801e64c3086829a379852807f62a9162c190209a9805512340ac2988314818062401c459b034680e368d84da4222ab5243b86680b129910d9c00)))
 else (bif Nat.ble i 8913 then (bif Nat.ble i 8911 then 0xe380010218c31ba10a609532400a9630015448d20020ac0c4e0388b3a0990d9c00
 else (bif Nat.ble i 8912 then 0x116780019b1b503e2067807ca2a110319901f8a96458204872e0658e49095025094c04b15481938289165c520cdc2b2051155c19b04e10d9c00
 else 0x66c4000f8819e))
 else (bif Nat.ble i 8914 then 0x6ec00000f248d01e593c0c4c034881a091168d99198e3500cd42708b404590d9c00
 else (bif Nat.ble i 8915 then 0x45a40000c9a9d0e5b05f22c993a397626005564100d0ca901208fc32450987dea220c9807a195ab3a45726880ce69e90dc401
 else 0x254800203f1203ffc1580e3a61812c4511ba10a6397032c72484a8e8695202b88a806272980c6a9c90d9c00))))
 else (bif Nat.ble i 8922 then (bif Nat.ble i 8919 then (bif Nat.ble i 8917 then 0x80fc000246c90035d9863f900b070d06381fb44805a194a043d09c6f30a586571571fbc052383a24428b4a881d853105f6a7a05910ac0b8e51015a42a01de8780483540802c3e85da93c063e0500c780e812ba2b00f146c21d28763a1a4e47fe0370d1ed9f01e08a604b15480cbe9d815d46f22313480c9c144195436916a45202cb8c4064d4e886ce0010dc401
 else (bif Nat.ble i 8918 then 0x12a400101f89020070ac071d30c12de318dd08531cb819639242548b509d015c454031394c0ca21488b562f90d9c00
 else 0x6fa8000278481021e84e0b0f168707448851695102de8ae05c72880906a8031f028063c07443a50ec0962288d1ed9f1d0d2a434006900c6a9c90d9c00))
 else (bif Nat.ble i 8920 then 0x392c00016f65c02c8c970ba92d837ee1d4106aaa8278481021e84e379852c70ec4a0e0e8910d1e2e407614c40b82390cfc43102e3944331f2b8802c3e85da93c063e050446d6a012ba2b00f146c21d28763e24678682e578e869391ff80dc347b67c6906d480f0453024f92a04b15480cbe9d815d46f22313480c9c144195436916bc5202cb8c4064d4e886e20090d9c00
 else (bif Nat.ble i 8921 then 0x1a4e0000f1ab900f34ae03bfb1840582c02150b2043197f046d91e099353480243f865715704a98ac09854f480fc4801c74c3024f8a2374214c72e0658e4909502ca8aa05711500c4e53032885222d88be45ac1f807863001325531cb10bc397626086e20090d9c00
 else 0x1c18001fcb08e38682940d8a19024b435021e84e06bb31c7ef0148dec0581c1d122407e30c6e8429816442b19f886205bf1900b7a2b8171ca201de8780953240078630031f028063c0743ffc15819402f10e943b024f8a2347b67c72484a815c4541a00348062729886e20090d9c00)))
 else (bif Nat.ble i 8925 then (bif Nat.ble i 8923 then 0x954000802c2b0e490a601e08a6049f25419382890d9c00
 else (bif Nat.ble i 8924 then 0x7240002150b205cf16c04afa9a0bed4f07434a9065713d04b7a740bf955c6e842990028630bac2aa3ffc15807863001325531cb51300c9e1788b6a2f90d9c00
 else 0x287400010f42704ffb062fcf4e070ec4a0e0e8910cf13163daabc467e2188171ca202eaa6a0c0156060ef858bab6ef1720cb80c7c0a02ac45d85e2955200d0e243a50ec682e57815d46d1a3db3e34836a47fe8378d001a422d893005971885bcb7710d9c00))
 else (bif Nat.ble i 8926 then 0x407e000130a4801e5cc30cae27a37984c417f2ab820d54b0bac2aa45bb17c0786300b7d7070264aa60ca01788b703f00f146e1711c9604cf25c5d7f84013855406530d8049f14472484a816545502b88a806272980c6a9c916d85203ac8fa45b22a43340a0101e8a102a981c03cb27021309a03140191bb013c43b86680b12990cbd41801e491a03db528189409831300d220682444bf66464ba3d10d9c00
 else (bif Nat.ble i 8927 then 0x1fd6000070711c123a160171c281c3714a383a28865fa1800ee429021e9220c7a09c87b61d0cdcd9e1b05350330a68c1938288154c0e22d78a437602788770cd00f248d203d1420c4a04c18980690d9c00
 else 0xffe00003ab8fa03c90346ec0468254c5602a48a60553278810448031380e21dc82639242548b5ecd0189ca6064e0a4330b14466c2d18f8819e220633245be0480c9a9d10d9c00))))))

private def hints1968 (i : Nat) : Nat :=
 (bif Nat.ble i 8952 then (bif Nat.ble i 8940 then (bif Nat.ble i 8934 then (bif Nat.ble i 8931 then (bif Nat.ble i 8929 then 0x101f80004a9920071d30c0aa6070fff0561ba10a637602780ae22a00f0c6001e491a0c4a04c18980690d9c00
 else (bif Nat.ble i 8930 then 0x2c38000a142a237d41680b261882784811fc4068383a24407c61e811954f02c885605bd15c0b8e51015a42a063d0740c740c018e01410d9c00
 else 0x387200016024a026acc71bec0b437b015c0d8a2c00eec3002e3850372c0c8707451010dc6401dc85203e10a8087a4890d9c00))
 else (bif Nat.ble i 8932 then 0x96e00074349d042f93422e2aa445850608b8e13900386304a98ac05a34cc80fc48031501903cb98605610386e84298de613101e18c003c923407b6a510d9c00
 else (bif Nat.ble i 8933 then 0x1fc400005930d00ada1e831d831063e07605c70a070745100fd42b01f0854043d2448b101390d9c00
 else 0x2c00001c3b12837d41680a861882784811b96064383a2440a8214816f45702e394405690a818e01410d9c00)))
 else (bif Nat.ble i 8937 then (bif Nat.ble i 8935 then 0x2cd0001c3912814184e013566380fdc301bd80ae3f880d00bba2c017d53602b687a0c760c418f81d8171c281c1d14403f50ac086e3200f842a021e92245cc09c32b89e8264d57086829a45cb0648120508254c9020040ac07631f46f30a50104d4c02a48a605614c418a40c031200e22e481a05711500b129910d9c00
 else (bif Nat.ble i 8936 then 0x3ff80000eae3e80f240d1bb011a09531580a92298154c9e20411200c4e0388b9e0990d9c00
 else 0x45d000007e2a59170812024f8a2397032c72484a8189ca6031aa721758554194429117045f0264aa639621783340a010d9c00))
 else (bif Nat.ble i 8938 then 0xdd800001e593c03c9234189806910341222d1b32331c6a08ba44e10d9c00
 else (bif Nat.ble i 8939 then 0x22ea000397626005564100d0ca901208fc32601e88b78d10c91426
 else 0x6568000f8b9a2))))
 else (bif Nat.ble i 8946 then (bif Nat.ble i 8943 then (bif Nat.ble i 8941 then 0x45d60005fab850140556182cde406834f819a445833709d
 else (bif Nat.ble i 8942 then 0x22d2000064d4e872d82f8e5d898015590403432a404823f0c9807a225f344440c664189409091cc1322d348406734f48b264e917688c
 else 0x393000176661c218cbf81d853c04c3a9a37984c432b8ab020d54b04c8a7c45381f881005081c74c31cad196075726080043e815440e1ba10a610984d06ec0468b4ec6302b88a805894c807863000f2c9e01eda944078240189409831300d220682444bf6640942288c985a21c9214c17585540a22ab80d0c7a031292a06354e45a66458132553066a138396c2a4194429032785e22c993a06734f45a6a2f90d9c00))
 else (bif Nat.ble i 8944 then 0x8b6c0001d647d02a981c3760278079246901e8a1062601a440d048897ecc8c985a201a18f439622a409424e0189c521c9214c049f2541940288b4cc5e06691160cdc2748bbe4610d9c00
 else (bif Nat.ble i 8945 then 0x14770001d00cdc218cbf899cf0013dbe0209875347f502486571561368be6269d780123a16026453e1c8626e4080284144ea70a33f02035d986387a31c0e0a4a0fe584712a5bbe05910ac0aa20704261341b960520c500646ec0468a5543502b485405894c80776190cbd41801e593c03db52880f0480312813062601a440d04886ce0010dc401
 else 0xc9800116913a)))
 else (bif Nat.ble i 8949 then (bif Nat.ble i 8947 then 0x11790001cb60be397626005564100d0ca901208fc32601e8897cd111789991594e08048354018f41d010fc271c1d14414285443370ac817149102eaa6a294d22c08caa78144557063b0500c720c019a84e0a53c3122c993a06734f48bb923117688c22f0c9435734b86afa9790d9c00
 else (bif Nat.ble i 8948 then 0x98400080fc48042613403cb986055303809fe978de61311bb013c195c4f40b129900f248d01eda940501558189409831300d066911619ca500881a091164c8c0341a7c44bf66433704e8cafda201b6aae32946c40716ac809554b22f328e036f5c4064ab680b05691ad0ac002575941af8b090d9c00
 else 0x1103000225fb320c4a0486556d10084c13))
 else (bif Nat.ble i 8950 then 0x8bd0000d5c52d
 else (bif Nat.ble i 8951 then 0x949000217e5fe145a5444bbb2a0bf6f0a21d28763fa81247f2024044194d2243b3e091d0b060bb7901b0d7f0360ac843da678810050850e9830a082d00c7a0e80d7661810fc271c3d18e372c0a470745101c4538038292805910ac0ad215017149102eaa6a3f9611c70f052831d82814aa86a29510c8529e1890d9c00
 else 0xbc500025275540cbe3690bf2ff1d0f27625e19505fb78502e1d5220090fe10c653434f0ac8255456182ede407275fc16dac6114e07e2040142176661c0e3a6181284511cb7196374214c72485301d853c03ab93005951540ae22a0189495031aa7240021f472d8548328852169d8c62d371805a6a2f915ca4a22f7c8c40f84c486e20090d9c00)))))
 else (bif Nat.ble i 8964 then (bif Nat.ble i 8958 then (bif Nat.ble i 8955 then (bif Nat.ble i 8953 then 0x50d000123c2d03478b901f94b702be95e40702c41146500cc8cae0a152d03fa81247f2024111b5a811dba70091d0b087b4cf07b8ae520401420c7a0e846ab3b81aecc3021f84e387a31c6e58148e0e8a2038292805910ac0ad215017149102eaa6a3f9611c70f052831d82814aa86a29510c8529e1890d9c00
 else (bif Nat.ble i 8954 then 0x2c08001c3c14a37d416867e2188278c812243b3e383a28887b4cf016f45702e29220c7a0e818e01410d9c00
 else 0x112180021d233e32fc67818f81d913a83002e2850383a244087e5100ee42922fa04e04a114472485301894951cb61520ca21485a6a2f915ca4a22f9c8c23d1c603320b80c4e6f401c4a803055bc8057a9b117c12e203c12003c922c0aa2070970e4302cc91e265fb9c0b469984261341bb011a0c5006448e72110ee19a128adcc05894c846332900f2c9e197a83003db528189409831300d220682444bf66464ba3d10d9c00))
 else (bif Nat.ble i 8956 then 0x1600000df705a1c3612809e12040b8a1400eec301c1d122372c0c8086a2b810fca201dc85203e10a88b3013831501902a881c376023407964f10d9c00
 else (bif Nat.ble i 8957 then 0x300000386024c67f41d81b44b502a1862372c0c808e652015042902b48540c7a0e818e01410d9c00
 else 0x3f60002830180fe20340586a7005f54d80ada1e8df705a063b0620c7c0ec13c24081714281c1d12203f50ac086a2b810fca201f085445fa09c80b058096d48f2139466274b9542ba8540b1d66c05bb9703a2c4e412f69d825c553073c0e2400e18c4ed33389b8e0a04a98ac10ba4d080ec4801c9d7f038e98610d05346e84298962e0901fd8aa458b0644baf2a0152c6002a891a05614c418a40c031200e22fc81a2f1b9bc17fe5d869013f05aeb16177061c680e3685d113c1b09b4834132bc66162f0cc8cae1f1333e44556a466c2d19168da81f1033c03e51508818cc91608121cb81963924254588f2d01284a60258aa40c9c1448aeea0116545221dc334457a04c86ce0010dc401)))
 else (bif Nat.ble i 8961 then (bif Nat.ble i 8959 then 0x1bb000003c923407964f031300d220682445a36646638d410d9c00
 else (bif Nat.ble i 8960 then 0x235a00072dc658dd085303ab93005711500c4a4a900087d06510a42d3b18c5a6e300b4d45f22b94941ee29dc8be72308f47180cdd2e03139bd00712a000af536207c25c05510380b32478168d331bb011a0c5006448e72109456e611d8dca03d94c446332900f2c9e197a83003db52880f0480312813062601a3057bc80a1e9f110341222fb25e44bf66486ce0010dc401
 else 0x66cc000f8819e2206332458204872484a81284a6064e0a233446c88b2a29117f12f22bd026064d4e872d82f8e5d89801559042ef7974068654809047e1948a5c32601e8657ed891801a222ff916306bc2c0a22ab833509c22c993a2fcbbc40ce69e90d9c00))
 else (bif Nat.ble i 8962 then 0x401200012a62b0127c511c9212a05951540c4e5310d9c00
 else (bif Nat.ble i 8963 then 0x5960007fe031032885f01e28dc176a1b00ec29e015d46f032fa7645b61f4195436918145201e18c008db1fc72c42f0e5d898
 else 0x5740002ac4368ffd06f05ff97604cf25c0b2e3105d993c06530d8396a17c16bac38127c51046d93039242548c083f816545502b88a806272980c6a9c916d85203ac8fa46062a480b047867898b03c4960068f2bc32c09f826153d203f120079730c21309a066814001eca5e40f84c486ce0010dc401))))
 else (bif Nat.ble i 8970 then (bif Nat.ble i 8967 then (bif Nat.ble i 8965 then 0x7458000197d3b0257a7204b15481954368327051
 else (bif Nat.ble i 8966 then 0xd1e8001f1233e340269066eecf05e286d19883460835554194c36117087e024f8a2397032c72484a8189ca623050a404c954c72c42f10d9c00
 else 0x20d0000bc52aa3ffc1f86806368254c561a3db48407e2407c48cf8b1f4c319bbb3c374214c6620d180f0c60110b4fe0ca61b019402f0b47720024f8a239242540ae22a0b1265a031394c2cefbb48b6c2901d647d2306152410452c3374b800f6531027fa7a33446c83340978c4e6f401c4a802de1bb806429d118212e02a981c05a34cc6ec04f031401921dc33405894c80792468cbd41801eda94407a284189409831300d220682444bf66464ba3d10d9c00))
 else (bif Nat.ble i 8968 then 0x8b84000127c511cb819639242540c4e5310d9c00
 else (bif Nat.ble i 8969 then 0x7f280001c1c4702e385027410b070dc528e0e8a221864aa32fd0c0077214810f49112a1e683097d0018f41385dc18721ed87434071b466e6cf0d855a41b0535037421507248530cc29a301e08a6049f2540962a9032705106510be4611148683ed481a3caf0cb027e09854f480fc4801e5cc3084c26819a050007b297903e13102d1a660c540640aa6070dd809e02c4a6403c318007924680f6d4a06250260c4c03486ce0010dc401
 else 0x25e800085f2680e641c412a62b016545502d1a66458506080fc48031501922e384e071d30c0aa6070dd08531bb013c03c318007924690d9c00)))
 else (bif Nat.ble i 8973 then (bif Nat.ble i 8971 then 0xb000006fb02d0e1c89401fb8600a2531c7f101a0e4313502ee8b0056d0f40c169b831d831063e07605c70a070745100fd42b01f0854043d244089ea7117302706290300c480388c2a0685d893b05aeb0e19e262c682e5791155a902b88a843b866886e20090d9c00
 else (bif Nat.ble i 8972 then 0xffe00003ab8fa03c90346ec0468254c5602a48a60553278810448031380e230b826397032c72484a8189ca6031aa7219a05001938290cd152f19888d8330b14466ced90cd85a31f1033c440c6648c24090e5885e1cbb13002ab208068654809047e1948a5c32601e8657ed891839a222ff938050155860b37901a0d3e06691160cdc2748c064610d9c00
 else 0x43da00018f41d111b59e022784e33226a07218a706738ae02eaa6a077162c8ab414015840e086d2fe10be4d06ec046903e13104c3a9a43b866865ea0c00f2c9e01eda944078240189409831300d220682444bf66486e20090d9c00))
 else (bif Nat.ble i 8974 then 0x17c000016bac38d01c6d0ce7316361369066465711155a922d1b50440c6648b04090e49095025094c04b154819382890ee19a22ca8a4457a04c17deaa8e5b05f1cbb13003432a404823f0c9807a230d344050122c19a84e065815622c993a06734f486ce0010dc401
 else (bif Nat.ble i 8975 then 0xcf100009ff62c493a57850e98321844ca0b354e04a4b7f8e1d8940a2d2a233f10c4874a1d8fe40482243b3e09290b060e38590f699e086329a0c7a0e80efebf8113c270d29318383a2447218a701e5d4002b485405c72880baa9a901f8c322ad05009852404bb32a015840e085f2680c500646ec04f103e13121dc3342515b9865ea0c00f248d01eda94407a284189409831300d220682444bf66486ce0010dc401
 else 0x34a40002db58c03cba80177061c80fc618d01c6d04c2920347b690217c9a0f8919f197a83033736788b46cc8d829a81c9214c05610386614d18127c950258aa440f84c4193828832885f21dc33403c923407b6a5118445206250260c4c03486ce0010dc401))))))

private def hints2016 (i : Nat) : Nat :=
 (bif Nat.ble i 8992 then (bif Nat.ble i 8984 then (bif Nat.ble i 8980 then (bif Nat.ble i 8978 then (bif Nat.ble i 8977 then 0xffe00003ab8fa03db0346ec046903e14a04a98ac054914c0aa64f015853120411200c4e038877209911559a1a0b3521a622bc16bac582e1d591cb819639242542ec4c38e87952031394c06354e41938290cc446c19858a2336168c7c40cf11031992310024396217872ec4c00d0ca901208fc32601e88c3cd1065813d22ff938050155860b37901a0d3e06691160cdc2748c3a4609966e70094a6630d7bcc03669f802cd2e00c3a7601574dc6b0297918612d1875e1801b55604cd780006255400acaa0012b530016aa3917b14621b3800437100486d43510da038
 else 0x21f000383a2888b0813817149106280300c7c0a067ca0c90e943b222ab34348f67c6c24d490d9c00)
 else (bif Nat.ble i 8979 then 0x374200007ca2a00f0453064e0a234011488c4ad210d9c00
 else 0xf2a00025b58cc489f11819546d1764e102f7bc244a8b9a101608f1c9612e1960558339cc58cf941902aa96006292e00d1e9f911559a1a0e15e099b5606c24d4915f8b31a0034845915c00c4a4a90dc401))
 else (bif Nat.ble i 8982 then (bif Nat.ble i 8981 then 0x40760000e3a618254c901ba10a6400415872e0658e4909501f28a804a129819382890d9c00
 else 0x2f7a00032c0ab079530900daab02ebbc2086e20090da86a)
 else (bif Nat.ble i 8983 then 0x118a0001ab8a5a462d5184b6b198913e23032a8da2545cd021a0a6901608f1c9612e19ce62c67ca0c81554b00314970068f4fc88aacd0d070af1b0935234006900c4a4a918a8521337e00041353018a40c1189c0d02a58c0396c17c81085090dc401
 else 0x63900003bb0c00a86188dcb03201dc85203e10a88b081390d9c00)))
 else (bif Nat.ble i 8988 then (bif Nat.ble i 8986 then (bif Nat.ble i 8985 then 0x1c9200006272980c4a4a90d9c00
 else 0x15280023150c00ca217c8c6629118c40d062803033e50648ac6cd118b89d)
 else (bif Nat.ble i 8987 then 0x463400072ec4c0cd152f01a195224598c804823f0ca55471948a5c33232b866c2d18cd9db219300f432bf6c40a22ab9168da81f1033c44be68819b04e11031991290dfe03e922c0aa246815853106250240c4e0380ce69e815e413
 else 0x95200080fc480fff056038e986049f1446e84298e5c0cb1c9212a05711500c4e5310d9c00))
 else (bif Nat.ble i 8990 then (bif Nat.ble i 8989 then 0x22d600035714b40256a3103e14c03b0a62176a4f0217c9a10dc401
 else 0x19a00000712a0002cd2d)
 else (bif Nat.ble i 8991 then 0x3c40007fe037118e86c02ba8de065f4ec0b2e31116d87d06550da0ca217c8c722900f0c600264aa608291f872c42f0e5d898
 else 0x8b5c00019353a))))
 else (bif Nat.ble i 9000 then (bif Nat.ble i 8996 then (bif Nat.ble i 8994 then (bif Nat.ble i 8993 then 0x19e200010b2ac015f4af
 else 0x3cc0001f1457101b0b02321962075927880043e825bc631d0d274095f548121662843194d0d332b20b5b5c00e4ebf82d758b0b9e2d8176661c17da9e065713d05fcaae17585548c822f90d9c00)
 else (bif Nat.ble i 8995 then 0xa080000b354e00d82b4010f4270cae27a38762507ef0148e0e89105fcaae33f10c40b22158171ca202eaa6a03bd0f02f14aa831f028063c07410a85900aea3690e943b04afa9a3ff41bc68f6cf8e8695202cb8c434006900c9a9d0e5a85f2322930379852c0256a3103e14c03cba6219a050086ce0010dc401
 else 0xb3400070ec4a050e93819f886206c360c890ecf8dcb02921ed33c03bb0c818f41d031d030022784e390c53821b4bf815a42a02eaa6a095f53432c09e9156828207c2623a1e548036aac00565500095a9801b34fc030e9d8055d371ab828c46464b480fc618254c9021b3800437100486d01c10da86a))
 else (bif Nat.ble i 8998 then (bif Nat.ble i 8997 then 0x2ecc000c39d3c05aeb0e4308bcc33c4c5892ae650600ab030f7c304ceb800949eff183be1615622ec2f14aa815d46d1a0b95e3ff41bc6906d48165c621a00348396a17c10524c0fff07e20090fe46491586e84298133c970270aa803c31800992a9832986c06500bc049f14472484a816545502b88a806272980c6a9c90d9c00
 else 0x3e2800048598a46432c4337cac827fd8b04feae0143a60c2820b402cd5380cae27a379852c0256a3103e14c03cba6219a050086ce0010dc401)
 else (bif Nat.ble i 8999 then 0xa1d00009ff60c166a9c067898b0cb027a01b556003669f8d5c146232625a0b4355c70d05281aecc7203f186091b2407f201601f844801dc84e38762507074488fde0290a2d2a233f10c40b2215815a42a02e394405d54d4077a1e0120d50198f95c0c7c0a018f01d111b5a821d28763e24678682e578d1ed9f1a41b5244626908c9629118f8a9085f268463d4b886e20090d9c00
 else 0xfff00004148fc095315872d44c101f89012d08be2c7d30c85750b0dd08531752dde22e588845af0a00f0c6016fae0e22169fc194c36032805e168ee40049f14472484a815c4541624cb4062729859df7690d9c00)))
 else (bif Nat.ble i 9004 then (bif Nat.ble i 9002 then (bif Nat.ble i 9001 then 0x3e3200066eed18f8919e1a3db3e44626908ca229066e970189cde803895005bc377103e12e1335e002ebbc200256a608ec6e501eca6235814b409fe9e8cd11b21abe28c464e4bc86e20090da86a
 else 0x32800001e18bc049f1446e84300e4909502b88a8054914c0c4e5310d9c00)
 else (bif Nat.ble i 9003 then 0x1ff8000054d1b80aea378165c6202a58c00caa1b419442f9195452
 else 0x98400080fc48042f93403cb98603894b807b297865713d0ce528037984c46ae29680db55701c5ab200b551804aaa590d9c00))
 else (bif Nat.ble i 9006 then (bif Nat.ble i 9005 then 0x8ca400101e8a1
 else 0xe0e800021f944043d24418f41390f6c3a2236b3c331c6a08cb44e10d9c00)
 else (bif Nat.ble i 9007 then 0x465c0008cb2a39195c0e12ecca8059b2804cbf738168d33062803232f5060897ecc8c9747a
 else 0x32c0000bdad3d04cca7e1e50bc01e745989517341756dde097324033c4c5900e8711a0b95e244f88c099e360204c6f12dac6608db1fc68fad48e4b097202c11e10be4d07c48cf8cbd418025197003cd2c00a42ac0cd152f19b9b3c45a36646650570ce05b21b05350330a68c093e4a8327051231c8a403c318072c42f10dc401)))))

private def hints (i : Nat) : Nat :=
 (bif Nat.ble i 7968 then (bif Nat.ble i 7440 then (bif Nat.ble i 7200 then (bif Nat.ble i 7056 then (bif Nat.ble i 7008 then hints0 i
 else hints48 i)
 else (bif Nat.ble i 7104 then hints96 i
 else (bif Nat.ble i 7152 then hints144 i
 else hints192 i)))
 else (bif Nat.ble i 7296 then (bif Nat.ble i 7248 then hints240 i
 else hints288 i)
 else (bif Nat.ble i 7344 then hints336 i
 else (bif Nat.ble i 7392 then hints384 i
 else hints432 i))))
 else (bif Nat.ble i 7680 then (bif Nat.ble i 7536 then (bif Nat.ble i 7488 then hints480 i
 else hints528 i)
 else (bif Nat.ble i 7584 then hints576 i
 else (bif Nat.ble i 7632 then hints624 i
 else hints672 i)))
 else (bif Nat.ble i 7824 then (bif Nat.ble i 7728 then hints720 i
 else (bif Nat.ble i 7776 then hints768 i
 else hints816 i))
 else (bif Nat.ble i 7872 then hints864 i
 else (bif Nat.ble i 7920 then hints912 i
 else hints960 i)))))
 else (bif Nat.ble i 8496 then (bif Nat.ble i 8208 then (bif Nat.ble i 8064 then (bif Nat.ble i 8016 then hints1008 i
 else hints1056 i)
 else (bif Nat.ble i 8112 then hints1104 i
 else (bif Nat.ble i 8160 then hints1152 i
 else hints1200 i)))
 else (bif Nat.ble i 8352 then (bif Nat.ble i 8256 then hints1248 i
 else (bif Nat.ble i 8304 then hints1296 i
 else hints1344 i))
 else (bif Nat.ble i 8400 then hints1392 i
 else (bif Nat.ble i 8448 then hints1440 i
 else hints1488 i))))
 else (bif Nat.ble i 8736 then (bif Nat.ble i 8592 then (bif Nat.ble i 8544 then hints1536 i
 else hints1584 i)
 else (bif Nat.ble i 8640 then hints1632 i
 else (bif Nat.ble i 8688 then hints1680 i
 else hints1728 i)))
 else (bif Nat.ble i 8880 then (bif Nat.ble i 8784 then hints1776 i
 else (bif Nat.ble i 8832 then hints1824 i
 else hints1872 i))
 else (bif Nat.ble i 8928 then hints1920 i
 else (bif Nat.ble i 8976 then hints1968 i
 else hints2016 i))))))

private def step (i : Nat) : Bool := run fact i 512 (fact i) (hints i)
private theorem stepOk6961 : interval step 6961 6977 = true := by decide +kernel
private theorem stepOk6977 : interval step 6977 6993 = true := by decide +kernel
private theorem stepOk6993 : interval step 6993 7009 = true := by decide +kernel
private theorem stepOk7009 : interval step 7009 7025 = true := by decide +kernel
private theorem stepOk7025 : interval step 7025 7041 = true := by decide +kernel
private theorem stepOk7041 : interval step 7041 7057 = true := by decide +kernel
private theorem stepOk7057 : interval step 7057 7073 = true := by decide +kernel
private theorem stepOk7073 : interval step 7073 7089 = true := by decide +kernel
private theorem stepOk7089 : interval step 7089 7105 = true := by decide +kernel
private theorem stepOk7105 : interval step 7105 7121 = true := by decide +kernel
private theorem stepOk7121 : interval step 7121 7137 = true := by decide +kernel
private theorem stepOk7137 : interval step 7137 7153 = true := by decide +kernel
private theorem stepOk7153 : interval step 7153 7169 = true := by decide +kernel
private theorem stepOk7169 : interval step 7169 7185 = true := by decide +kernel
private theorem stepOk7185 : interval step 7185 7201 = true := by decide +kernel
private theorem stepOk7201 : interval step 7201 7217 = true := by decide +kernel
private theorem stepOk7217 : interval step 7217 7233 = true := by decide +kernel
private theorem stepOk7233 : interval step 7233 7249 = true := by decide +kernel
private theorem stepOk7249 : interval step 7249 7265 = true := by decide +kernel
private theorem stepOk7265 : interval step 7265 7281 = true := by decide +kernel
private theorem stepOk7281 : interval step 7281 7297 = true := by decide +kernel
private theorem stepOk7297 : interval step 7297 7313 = true := by decide +kernel
private theorem stepOk7313 : interval step 7313 7329 = true := by decide +kernel
private theorem stepOk7329 : interval step 7329 7345 = true := by decide +kernel
private theorem stepOk7345 : interval step 7345 7361 = true := by decide +kernel
private theorem stepOk7361 : interval step 7361 7377 = true := by decide +kernel
private theorem stepOk7377 : interval step 7377 7393 = true := by decide +kernel
private theorem stepOk7393 : interval step 7393 7409 = true := by decide +kernel
private theorem stepOk7409 : interval step 7409 7425 = true := by decide +kernel
private theorem stepOk7425 : interval step 7425 7441 = true := by decide +kernel
private theorem stepOk7441 : interval step 7441 7457 = true := by decide +kernel
private theorem stepOk7457 : interval step 7457 7473 = true := by decide +kernel
private theorem stepOk7473 : interval step 7473 7489 = true := by decide +kernel
private theorem stepOk7489 : interval step 7489 7505 = true := by decide +kernel
private theorem stepOk7505 : interval step 7505 7521 = true := by decide +kernel
private theorem stepOk7521 : interval step 7521 7537 = true := by decide +kernel
private theorem stepOk7537 : interval step 7537 7553 = true := by decide +kernel
private theorem stepOk7553 : interval step 7553 7569 = true := by decide +kernel
private theorem stepOk7569 : interval step 7569 7585 = true := by decide +kernel
private theorem stepOk7585 : interval step 7585 7601 = true := by decide +kernel
private theorem stepOk7601 : interval step 7601 7617 = true := by decide +kernel
private theorem stepOk7617 : interval step 7617 7633 = true := by decide +kernel
private theorem stepOk7633 : interval step 7633 7649 = true := by decide +kernel
private theorem stepOk7649 : interval step 7649 7665 = true := by decide +kernel
private theorem stepOk7665 : interval step 7665 7681 = true := by decide +kernel
private theorem stepOk7681 : interval step 7681 7697 = true := by decide +kernel
private theorem stepOk7697 : interval step 7697 7713 = true := by decide +kernel
private theorem stepOk7713 : interval step 7713 7729 = true := by decide +kernel
private theorem stepOk7729 : interval step 7729 7745 = true := by decide +kernel
private theorem stepOk7745 : interval step 7745 7761 = true := by decide +kernel
private theorem stepOk7761 : interval step 7761 7777 = true := by decide +kernel
private theorem stepOk7777 : interval step 7777 7793 = true := by decide +kernel
private theorem stepOk7793 : interval step 7793 7809 = true := by decide +kernel
private theorem stepOk7809 : interval step 7809 7825 = true := by decide +kernel
private theorem stepOk7825 : interval step 7825 7841 = true := by decide +kernel
private theorem stepOk7841 : interval step 7841 7857 = true := by decide +kernel
private theorem stepOk7857 : interval step 7857 7873 = true := by decide +kernel
private theorem stepOk7873 : interval step 7873 7889 = true := by decide +kernel
private theorem stepOk7889 : interval step 7889 7905 = true := by decide +kernel
private theorem stepOk7905 : interval step 7905 7921 = true := by decide +kernel
private theorem stepOk7921 : interval step 7921 7937 = true := by decide +kernel
private theorem stepOk7937 : interval step 7937 7953 = true := by decide +kernel
private theorem stepOk7953 : interval step 7953 7969 = true := by decide +kernel
private theorem stepOk7969 : interval step 7969 7985 = true := by decide +kernel
private theorem stepOk7985 : interval step 7985 8001 = true := by decide +kernel
private theorem stepOk8001 : interval step 8001 8017 = true := by decide +kernel
private theorem stepOk8017 : interval step 8017 8033 = true := by decide +kernel
private theorem stepOk8033 : interval step 8033 8049 = true := by decide +kernel
private theorem stepOk8049 : interval step 8049 8065 = true := by decide +kernel
private theorem stepOk8065 : interval step 8065 8081 = true := by decide +kernel
private theorem stepOk8081 : interval step 8081 8097 = true := by decide +kernel
private theorem stepOk8097 : interval step 8097 8113 = true := by decide +kernel
private theorem stepOk8113 : interval step 8113 8129 = true := by decide +kernel
private theorem stepOk8129 : interval step 8129 8145 = true := by decide +kernel
private theorem stepOk8145 : interval step 8145 8161 = true := by decide +kernel
private theorem stepOk8161 : interval step 8161 8177 = true := by decide +kernel
private theorem stepOk8177 : interval step 8177 8193 = true := by decide +kernel
private theorem stepOk8193 : interval step 8193 8209 = true := by decide +kernel
private theorem stepOk8209 : interval step 8209 8225 = true := by decide +kernel
private theorem stepOk8225 : interval step 8225 8241 = true := by decide +kernel
private theorem stepOk8241 : interval step 8241 8257 = true := by decide +kernel
private theorem stepOk8257 : interval step 8257 8273 = true := by decide +kernel
private theorem stepOk8273 : interval step 8273 8289 = true := by decide +kernel
private theorem stepOk8289 : interval step 8289 8305 = true := by decide +kernel
private theorem stepOk8305 : interval step 8305 8321 = true := by decide +kernel
private theorem stepOk8321 : interval step 8321 8337 = true := by decide +kernel
private theorem stepOk8337 : interval step 8337 8353 = true := by decide +kernel
private theorem stepOk8353 : interval step 8353 8369 = true := by decide +kernel
private theorem stepOk8369 : interval step 8369 8385 = true := by decide +kernel
private theorem stepOk8385 : interval step 8385 8401 = true := by decide +kernel
private theorem stepOk8401 : interval step 8401 8417 = true := by decide +kernel
private theorem stepOk8417 : interval step 8417 8433 = true := by decide +kernel
private theorem stepOk8433 : interval step 8433 8449 = true := by decide +kernel
private theorem stepOk8449 : interval step 8449 8465 = true := by decide +kernel
private theorem stepOk8465 : interval step 8465 8481 = true := by decide +kernel
private theorem stepOk8481 : interval step 8481 8497 = true := by decide +kernel
private theorem stepOk8497 : interval step 8497 8513 = true := by decide +kernel
private theorem stepOk8513 : interval step 8513 8529 = true := by decide +kernel
private theorem stepOk8529 : interval step 8529 8545 = true := by decide +kernel
private theorem stepOk8545 : interval step 8545 8561 = true := by decide +kernel
private theorem stepOk8561 : interval step 8561 8577 = true := by decide +kernel
private theorem stepOk8577 : interval step 8577 8593 = true := by decide +kernel
private theorem stepOk8593 : interval step 8593 8609 = true := by decide +kernel
private theorem stepOk8609 : interval step 8609 8625 = true := by decide +kernel
private theorem stepOk8625 : interval step 8625 8641 = true := by decide +kernel
private theorem stepOk8641 : interval step 8641 8657 = true := by decide +kernel
private theorem stepOk8657 : interval step 8657 8673 = true := by decide +kernel
private theorem stepOk8673 : interval step 8673 8689 = true := by decide +kernel
private theorem stepOk8689 : interval step 8689 8705 = true := by decide +kernel
private theorem stepOk8705 : interval step 8705 8721 = true := by decide +kernel
private theorem stepOk8721 : interval step 8721 8737 = true := by decide +kernel
private theorem stepOk8737 : interval step 8737 8753 = true := by decide +kernel
private theorem stepOk8753 : interval step 8753 8769 = true := by decide +kernel
private theorem stepOk8769 : interval step 8769 8785 = true := by decide +kernel
private theorem stepOk8785 : interval step 8785 8801 = true := by decide +kernel
private theorem stepOk8801 : interval step 8801 8817 = true := by decide +kernel
private theorem stepOk8817 : interval step 8817 8833 = true := by decide +kernel
private theorem stepOk8833 : interval step 8833 8849 = true := by decide +kernel
private theorem stepOk8849 : interval step 8849 8865 = true := by decide +kernel
private theorem stepOk8865 : interval step 8865 8881 = true := by decide +kernel
private theorem stepOk8881 : interval step 8881 8897 = true := by decide +kernel
private theorem stepOk8897 : interval step 8897 8913 = true := by decide +kernel
private theorem stepOk8913 : interval step 8913 8929 = true := by decide +kernel
private theorem stepOk8929 : interval step 8929 8945 = true := by decide +kernel
private theorem stepOk8945 : interval step 8945 8961 = true := by decide +kernel
private theorem stepOk8961 : interval step 8961 8977 = true := by decide +kernel
private theorem stepOk8977 : interval step 8977 8993 = true := by decide +kernel
private theorem stepOk8993 : interval step 8993 9009 = true := by decide +kernel
private theorem stepAll : interval step 6961 9009 = true :=
  (intervals (intervals (intervals (intervals (intervals (intervals (intervals stepOk6961 stepOk6977) (intervals stepOk6993 stepOk7009)) (intervals (intervals stepOk7025 stepOk7041) (intervals stepOk7057 stepOk7073))) (intervals (intervals (intervals stepOk7089 stepOk7105) (intervals stepOk7121 stepOk7137)) (intervals (intervals stepOk7153 stepOk7169) (intervals stepOk7185 stepOk7201)))) (intervals (intervals (intervals (intervals stepOk7217 stepOk7233) (intervals stepOk7249 stepOk7265)) (intervals (intervals stepOk7281 stepOk7297) (intervals stepOk7313 stepOk7329))) (intervals (intervals (intervals stepOk7345 stepOk7361) (intervals stepOk7377 stepOk7393)) (intervals (intervals stepOk7409 stepOk7425) (intervals stepOk7441 stepOk7457))))) (intervals (intervals (intervals (intervals (intervals stepOk7473 stepOk7489) (intervals stepOk7505 stepOk7521)) (intervals (intervals stepOk7537 stepOk7553) (intervals stepOk7569 stepOk7585))) (intervals (intervals (intervals stepOk7601 stepOk7617) (intervals stepOk7633 stepOk7649)) (intervals (intervals stepOk7665 stepOk7681) (intervals stepOk7697 stepOk7713)))) (intervals (intervals (intervals (intervals stepOk7729 stepOk7745) (intervals stepOk7761 stepOk7777)) (intervals (intervals stepOk7793 stepOk7809) (intervals stepOk7825 stepOk7841))) (intervals (intervals (intervals stepOk7857 stepOk7873) (intervals stepOk7889 stepOk7905)) (intervals (intervals stepOk7921 stepOk7937) (intervals stepOk7953 stepOk7969)))))) (intervals (intervals (intervals (intervals (intervals (intervals stepOk7985 stepOk8001) (intervals stepOk8017 stepOk8033)) (intervals (intervals stepOk8049 stepOk8065) (intervals stepOk8081 stepOk8097))) (intervals (intervals (intervals stepOk8113 stepOk8129) (intervals stepOk8145 stepOk8161)) (intervals (intervals stepOk8177 stepOk8193) (intervals stepOk8209 stepOk8225)))) (intervals (intervals (intervals (intervals stepOk8241 stepOk8257) (intervals stepOk8273 stepOk8289)) (intervals (intervals stepOk8305 stepOk8321) (intervals stepOk8337 stepOk8353))) (intervals (intervals (intervals stepOk8369 stepOk8385) (intervals stepOk8401 stepOk8417)) (intervals (intervals stepOk8433 stepOk8449) (intervals stepOk8465 stepOk8481))))) (intervals (intervals (intervals (intervals (intervals stepOk8497 stepOk8513) (intervals stepOk8529 stepOk8545)) (intervals (intervals stepOk8561 stepOk8577) (intervals stepOk8593 stepOk8609))) (intervals (intervals (intervals stepOk8625 stepOk8641) (intervals stepOk8657 stepOk8673)) (intervals (intervals stepOk8689 stepOk8705) (intervals stepOk8721 stepOk8737)))) (intervals (intervals (intervals (intervals stepOk8753 stepOk8769) (intervals stepOk8785 stepOk8801)) (intervals (intervals stepOk8817 stepOk8833) (intervals stepOk8849 stepOk8865))) (intervals (intervals (intervals stepOk8881 stepOk8897) (intervals stepOk8913 stepOk8929)) (intervals (intervals stepOk8945 stepOk8961) (intervals stepOk8977 stepOk8993)))))))

theorem valid {p : Nat → Prop} (good : Good p)
    (prior : ∀ i, i < 6961 → Holds p (fact i)) :
    ∀ i, i < 9009 → Holds p (fact i) := by
  intro i hi
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases early : i < 6961
    · exact prior i early
    apply sound (d := 512) (w := hints i) good (fun j hj => ih j hj (by omega))
    exact List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega))

end Erdos151.Order67.Master.Priv.Six.Data.Step0
