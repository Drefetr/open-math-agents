import order67_lean.master.PrivSixCheck
import order67_lean.master.PrivSixData

/-! Graph constraints justifying clauses 2048 to 4095. -/
namespace Erdos151.Order67.Master.Priv.Six.Data.Input1
set_option maxHeartbeats 16000000
set_option maxRecDepth 6000
private def why0 (i : Nat) : Reason :=
 (bif Nat.ble i 2071 then (bif Nat.ble i 2059 then (bif Nat.ble i 2053 then (bif Nat.ble i 2050 then (bif Nat.ble i 2048 then .alpha [0, 4] [2, 4, 5, 7, 22, 23]
 else (bif Nat.ble i 2049 then .alpha [0, 4] [2, 4, 5, 8, 21, 24]
 else .alpha [0, 4] [2, 4, 5, 8, 22, 23]))
 else (bif Nat.ble i 2051 then .alpha [0, 4] [2, 4, 5, 8, 22, 24]
 else (bif Nat.ble i 2052 then .alpha [0, 4] [2, 4, 5, 8, 23, 24]
 else .alpha [0, 4] [2, 4, 7, 8, 21, 22])))
 else (bif Nat.ble i 2056 then (bif Nat.ble i 2054 then .alpha [0, 4] [2, 4, 7, 8, 21, 23]
 else (bif Nat.ble i 2055 then .alpha [0, 4] [2, 4, 7, 8, 21, 24]
 else .alpha [0, 4] [2, 4, 7, 8, 22, 23]))
 else (bif Nat.ble i 2057 then .alpha [0, 4] [2, 4, 7, 8, 22, 24]
 else (bif Nat.ble i 2058 then .alpha [0, 4] [2, 4, 7, 8, 23, 24]
 else .alpha [0, 4] [2, 5, 7, 8, 21, 23]))))
 else (bif Nat.ble i 2065 then (bif Nat.ble i 2062 then (bif Nat.ble i 2060 then .alpha [0, 4] [2, 5, 7, 8, 21, 24]
 else (bif Nat.ble i 2061 then .alpha [0, 4] [2, 5, 7, 8, 22, 23]
 else .alpha [0, 4] [2, 5, 7, 8, 22, 24]))
 else (bif Nat.ble i 2063 then .alpha [0, 4] [2, 5, 7, 8, 23, 24]
 else (bif Nat.ble i 2064 then .alpha [0, 4] [2, 5, 7, 21, 22, 23]
 else .alpha [0, 4] [2, 5, 7, 21, 23, 24])))
 else (bif Nat.ble i 2068 then (bif Nat.ble i 2066 then .alpha [0, 4] [2, 5, 8, 21, 23, 24]
 else (bif Nat.ble i 2067 then .alpha [0, 4] [2, 5, 8, 22, 23, 24]
 else .alpha [0, 4] [2, 7, 8, 21, 22, 23]))
 else (bif Nat.ble i 2069 then .alpha [0, 4] [2, 7, 8, 21, 23, 24]
 else (bif Nat.ble i 2070 then .alpha [0, 4] [2, 7, 8, 22, 23, 24]
 else .alpha [0, 4] [3, 4, 6, 7, 22, 24])))))
 else (bif Nat.ble i 2083 then (bif Nat.ble i 2077 then (bif Nat.ble i 2074 then (bif Nat.ble i 2072 then .alpha [0, 4] [3, 4, 6, 7, 23, 24]
 else (bif Nat.ble i 2073 then .alpha [0, 4] [3, 4, 6, 8, 21, 23]
 else .alpha [0, 4] [3, 4, 6, 8, 21, 24]))
 else (bif Nat.ble i 2075 then .alpha [0, 4] [3, 4, 6, 8, 22, 23]
 else (bif Nat.ble i 2076 then .alpha [0, 4] [3, 4, 6, 8, 22, 24]
 else .alpha [0, 4] [3, 4, 6, 8, 23, 24])))
 else (bif Nat.ble i 2080 then (bif Nat.ble i 2078 then .alpha [0, 4] [3, 4, 7, 8, 21, 23]
 else (bif Nat.ble i 2079 then .alpha [0, 4] [3, 4, 7, 8, 21, 24]
 else .alpha [0, 4] [3, 4, 7, 8, 22, 23]))
 else (bif Nat.ble i 2081 then .alpha [0, 4] [3, 4, 7, 8, 22, 24]
 else (bif Nat.ble i 2082 then .alpha [0, 4] [3, 4, 7, 8, 23, 24]
 else .alpha [0, 4] [3, 6, 7, 8, 21, 23]))))
 else (bif Nat.ble i 2089 then (bif Nat.ble i 2086 then (bif Nat.ble i 2084 then .alpha [0, 4] [3, 6, 7, 8, 22, 24]
 else (bif Nat.ble i 2085 then .alpha [0, 4] [3, 6, 7, 8, 23, 24]
 else .alpha [0, 4] [3, 6, 7, 21, 22, 23]))
 else (bif Nat.ble i 2087 then .alpha [0, 4] [3, 6, 7, 21, 22, 24]
 else (bif Nat.ble i 2088 then .alpha [0, 4] [3, 6, 7, 22, 23, 24]
 else .alpha [0, 4] [3, 6, 8, 22, 23, 24])))
 else (bif Nat.ble i 2092 then (bif Nat.ble i 2090 then .alpha [0, 4] [3, 7, 8, 22, 23, 24]
 else (bif Nat.ble i 2091 then .alpha [0, 4] [4, 5, 7, 8, 21, 24]
 else .alpha [0, 4] [4, 5, 7, 8, 22, 24]))
 else (bif Nat.ble i 2093 then .alpha [0, 4] [4, 5, 7, 8, 23, 24]
 else (bif Nat.ble i 2094 then .alpha [0, 4] [4, 5, 7, 21, 22, 24]
 else .alpha [0, 4] [4, 6, 7, 8, 22, 24]))))))

private def why48 (i : Nat) : Reason :=
 (bif Nat.ble i 2119 then (bif Nat.ble i 2107 then (bif Nat.ble i 2101 then (bif Nat.ble i 2098 then (bif Nat.ble i 2096 then .alpha [0, 4] [4, 6, 7, 8, 23, 24]
 else (bif Nat.ble i 2097 then .alpha [0, 4] [4, 6, 7, 21, 22, 23]
 else .alpha [0, 4] [4, 6, 7, 21, 22, 24]))
 else (bif Nat.ble i 2099 then .alpha [0, 4] [4, 6, 8, 22, 23, 24]
 else (bif Nat.ble i 2100 then .alpha [0, 4] [4, 7, 8, 21, 22, 23]
 else .alpha [0, 4] [4, 7, 8, 21, 22, 24])))
 else (bif Nat.ble i 2104 then (bif Nat.ble i 2102 then .alpha [0, 4] [4, 7, 8, 21, 23, 24]
 else (bif Nat.ble i 2103 then .alpha [0, 4] [4, 7, 8, 22, 23, 24]
 else .alpha [0, 4] [5, 6, 7, 21, 22, 23]))
 else (bif Nat.ble i 2105 then .alpha [0, 5] [0, 1, 5, 6, 25, 26]
 else (bif Nat.ble i 2106 then .alpha [0, 5] [0, 2, 5, 7, 25, 26]
 else .alpha [0, 5] [0, 2, 5, 7, 25, 27]))))
 else (bif Nat.ble i 2113 then (bif Nat.ble i 2110 then (bif Nat.ble i 2108 then .alpha [0, 5] [0, 2, 5, 7, 26, 27]
 else (bif Nat.ble i 2109 then .alpha [0, 5] [0, 3, 6, 7, 25, 26]
 else .alpha [0, 5] [0, 4, 5, 7, 25, 26]))
 else (bif Nat.ble i 2111 then .alpha [0, 5] [0, 4, 6, 7, 25, 26]
 else (bif Nat.ble i 2112 then .alpha [0, 5] [0, 5, 6, 7, 25, 26]
 else .alpha [0, 5] [0, 5, 6, 7, 25, 27])))
 else (bif Nat.ble i 2116 then (bif Nat.ble i 2114 then .alpha [0, 5] [0, 5, 6, 7, 26, 27]
 else (bif Nat.ble i 2115 then .alpha [0, 5] [0, 5, 6, 25, 26, 27]
 else .alpha [0, 5] [0, 6, 7, 25, 26, 27]))
 else (bif Nat.ble i 2117 then .alpha [0, 5] [1, 2, 5, 8, 25, 27]
 else (bif Nat.ble i 2118 then .alpha [0, 5] [1, 2, 5, 8, 26, 27]
 else .alpha [0, 5] [1, 2, 5, 8, 27, 28])))))
 else (bif Nat.ble i 2131 then (bif Nat.ble i 2125 then (bif Nat.ble i 2122 then (bif Nat.ble i 2120 then .alpha [0, 5] [1, 3, 5, 8, 25, 26]
 else (bif Nat.ble i 2121 then .alpha [0, 5] [1, 3, 5, 8, 25, 27]
 else .alpha [0, 5] [1, 3, 5, 8, 25, 28]))
 else (bif Nat.ble i 2123 then .alpha [0, 5] [1, 3, 6, 8, 25, 26]
 else (bif Nat.ble i 2124 then .alpha [0, 5] [1, 3, 6, 8, 25, 27]
 else .alpha [0, 5] [1, 3, 6, 8, 25, 28])))
 else (bif Nat.ble i 2128 then (bif Nat.ble i 2126 then .alpha [0, 5] [1, 3, 6, 8, 26, 27]
 else (bif Nat.ble i 2127 then .alpha [0, 5] [1, 3, 6, 8, 26, 28]
 else .alpha [0, 5] [1, 3, 6, 8, 27, 28]))
 else (bif Nat.ble i 2129 then .alpha [0, 5] [1, 4, 5, 8, 25, 26]
 else (bif Nat.ble i 2130 then .alpha [0, 5] [1, 4, 5, 8, 25, 27]
 else .alpha [0, 5] [1, 4, 5, 8, 25, 28]))))
 else (bif Nat.ble i 2137 then (bif Nat.ble i 2134 then (bif Nat.ble i 2132 then .alpha [0, 5] [1, 4, 5, 8, 26, 27]
 else (bif Nat.ble i 2133 then .alpha [0, 5] [1, 4, 6, 8, 25, 27]
 else .alpha [0, 5] [1, 4, 6, 8, 26, 27]))
 else (bif Nat.ble i 2135 then .alpha [0, 5] [1, 5, 6, 8, 25, 27]
 else (bif Nat.ble i 2136 then .alpha [0, 5] [1, 5, 6, 8, 25, 28]
 else .alpha [0, 5] [1, 5, 6, 8, 26, 27])))
 else (bif Nat.ble i 2140 then (bif Nat.ble i 2138 then .alpha [0, 5] [1, 5, 6, 8, 27, 28]
 else (bif Nat.ble i 2139 then .alpha [0, 5] [1, 5, 8, 25, 27, 28]
 else .alpha [0, 5] [1, 6, 8, 25, 27, 28]))
 else (bif Nat.ble i 2141 then .alpha [0, 5] [2, 3, 5, 8, 25, 28]
 else (bif Nat.ble i 2142 then .alpha [0, 5] [2, 3, 5, 8, 26, 28]
 else .alpha [0, 5] [2, 3, 7, 8, 25, 28]))))))

private def why96 (i : Nat) : Reason :=
 (bif Nat.ble i 2167 then (bif Nat.ble i 2155 then (bif Nat.ble i 2149 then (bif Nat.ble i 2146 then (bif Nat.ble i 2144 then .alpha [0, 5] [2, 3, 7, 8, 26, 28]
 else (bif Nat.ble i 2145 then .alpha [0, 5] [2, 3, 7, 8, 27, 28]
 else .alpha [0, 5] [2, 4, 5, 8, 25, 28]))
 else (bif Nat.ble i 2147 then .alpha [0, 5] [2, 4, 5, 8, 26, 28]
 else (bif Nat.ble i 2148 then .alpha [0, 5] [2, 4, 5, 8, 27, 28]
 else .alpha [0, 5] [2, 4, 7, 8, 25, 27])))
 else (bif Nat.ble i 2152 then (bif Nat.ble i 2150 then .alpha [0, 5] [2, 4, 7, 8, 25, 28]
 else (bif Nat.ble i 2151 then .alpha [0, 5] [2, 4, 7, 8, 26, 27]
 else .alpha [0, 5] [2, 4, 7, 8, 26, 28]))
 else (bif Nat.ble i 2153 then .alpha [0, 5] [2, 4, 7, 8, 27, 28]
 else (bif Nat.ble i 2154 then .alpha [0, 5] [2, 5, 7, 8, 25, 27]
 else .alpha [0, 5] [2, 5, 7, 8, 25, 28]))))
 else (bif Nat.ble i 2161 then (bif Nat.ble i 2158 then (bif Nat.ble i 2156 then .alpha [0, 5] [2, 5, 7, 8, 26, 27]
 else (bif Nat.ble i 2157 then .alpha [0, 5] [2, 5, 7, 8, 26, 28]
 else .alpha [0, 5] [2, 5, 7, 8, 27, 28]))
 else (bif Nat.ble i 2159 then .alpha [0, 5] [2, 5, 7, 25, 26, 27]
 else (bif Nat.ble i 2160 then .alpha [0, 5] [2, 5, 7, 25, 26, 28]
 else .alpha [0, 5] [2, 5, 7, 25, 27, 28])))
 else (bif Nat.ble i 2164 then (bif Nat.ble i 2162 then .alpha [0, 5] [2, 5, 8, 26, 27, 28]
 else (bif Nat.ble i 2163 then .alpha [0, 5] [2, 7, 8, 25, 27, 28]
 else .alpha [0, 5] [2, 7, 8, 26, 27, 28]))
 else (bif Nat.ble i 2165 then .alpha [0, 5] [3, 4, 6, 8, 26, 27]
 else (bif Nat.ble i 2166 then .alpha [0, 5] [3, 4, 6, 8, 26, 28]
 else .alpha [0, 5] [3, 4, 6, 8, 27, 28])))))
 else (bif Nat.ble i 2179 then (bif Nat.ble i 2173 then (bif Nat.ble i 2170 then (bif Nat.ble i 2168 then .alpha [0, 5] [3, 4, 7, 8, 26, 27]
 else (bif Nat.ble i 2169 then .alpha [0, 5] [3, 4, 7, 8, 26, 28]
 else .alpha [0, 5] [3, 4, 7, 8, 27, 28]))
 else (bif Nat.ble i 2171 then .alpha [0, 5] [3, 6, 7, 8, 26, 27]
 else (bif Nat.ble i 2172 then .alpha [0, 5] [3, 6, 7, 8, 26, 28]
 else .alpha [0, 5] [3, 6, 7, 8, 27, 28])))
 else (bif Nat.ble i 2176 then (bif Nat.ble i 2174 then .alpha [0, 5] [3, 6, 7, 25, 26, 28]
 else (bif Nat.ble i 2175 then .alpha [0, 5] [3, 6, 7, 26, 27, 28]
 else .alpha [0, 5] [3, 6, 8, 26, 27, 28]))
 else (bif Nat.ble i 2177 then .alpha [0, 5] [3, 7, 8, 26, 27, 28]
 else (bif Nat.ble i 2178 then .alpha [0, 5] [4, 5, 7, 8, 27, 28]
 else .alpha [0, 5] [4, 5, 8, 26, 27, 28]))))
 else (bif Nat.ble i 2185 then (bif Nat.ble i 2182 then (bif Nat.ble i 2180 then .alpha [0, 5] [4, 6, 7, 8, 26, 28]
 else (bif Nat.ble i 2181 then .alpha [0, 5] [4, 6, 7, 8, 27, 28]
 else .alpha [0, 5] [4, 6, 7, 26, 27, 28]))
 else (bif Nat.ble i 2183 then .alpha [0, 5] [4, 7, 8, 26, 27, 28]
 else (bif Nat.ble i 2184 then .alpha [1, 2] [0, 1, 9, 10, 13, 14]
 else .alpha [1, 2] [0, 2, 9, 10, 13, 15])))
 else (bif Nat.ble i 2188 then (bif Nat.ble i 2186 then .alpha [1, 2] [0, 2, 9, 11, 13, 14]
 else (bif Nat.ble i 2187 then .alpha [1, 2] [0, 2, 9, 11, 13, 15]
 else .alpha [1, 2] [0, 2, 9, 11, 14, 15]))
 else (bif Nat.ble i 2189 then .alpha [1, 2] [0, 3, 9, 11, 14, 15]
 else (bif Nat.ble i 2190 then .alpha [1, 2] [0, 3, 10, 11, 13, 15]
 else .alpha [1, 2] [0, 3, 10, 11, 14, 15]))))))

private def why144 (i : Nat) : Reason :=
 (bif Nat.ble i 2215 then (bif Nat.ble i 2203 then (bif Nat.ble i 2197 then (bif Nat.ble i 2194 then (bif Nat.ble i 2192 then .alpha [1, 2] [0, 4, 9, 11, 14, 15]
 else (bif Nat.ble i 2193 then .alpha [1, 2] [0, 4, 10, 11, 13, 15]
 else .alpha [1, 2] [0, 4, 10, 11, 14, 15]))
 else (bif Nat.ble i 2195 then .alpha [1, 2] [0, 9, 10, 11, 13, 14]
 else (bif Nat.ble i 2196 then .alpha [1, 2] [0, 9, 10, 11, 13, 15]
 else .alpha [1, 2] [0, 9, 10, 11, 14, 15])))
 else (bif Nat.ble i 2200 then (bif Nat.ble i 2198 then .alpha [1, 2] [0, 9, 10, 13, 14, 15]
 else (bif Nat.ble i 2199 then .alpha [1, 2] [0, 9, 11, 13, 14, 15]
 else .alpha [1, 2] [0, 10, 11, 13, 14, 15]))
 else (bif Nat.ble i 2201 then .alpha [1, 2] [1, 2, 9, 12, 13, 16]
 else (bif Nat.ble i 2202 then .alpha [1, 2] [1, 3, 9, 12, 13, 16]
 else .alpha [1, 2] [1, 3, 9, 12, 14, 16]))))
 else (bif Nat.ble i 2209 then (bif Nat.ble i 2206 then (bif Nat.ble i 2204 then .alpha [1, 2] [1, 3, 10, 12, 13, 16]
 else (bif Nat.ble i 2205 then .alpha [1, 2] [1, 3, 10, 12, 14, 16]
 else .alpha [1, 2] [1, 4, 9, 12, 13, 14]))
 else (bif Nat.ble i 2207 then .alpha [1, 2] [1, 4, 9, 12, 13, 16]
 else (bif Nat.ble i 2208 then .alpha [1, 2] [1, 4, 9, 12, 14, 16]
 else .alpha [1, 2] [1, 4, 10, 12, 13, 14])))
 else (bif Nat.ble i 2212 then (bif Nat.ble i 2210 then .alpha [1, 2] [1, 4, 10, 12, 13, 16]
 else (bif Nat.ble i 2211 then .alpha [1, 2] [1, 4, 10, 12, 14, 16]
 else .alpha [1, 2] [1, 9, 10, 12, 13, 16]))
 else (bif Nat.ble i 2213 then .alpha [1, 2] [1, 9, 10, 12, 14, 16]
 else (bif Nat.ble i 2214 then .alpha [1, 2] [1, 9, 12, 13, 14, 16]
 else .alpha [1, 2] [1, 10, 12, 13, 14, 16])))))
 else (bif Nat.ble i 2227 then (bif Nat.ble i 2221 then (bif Nat.ble i 2218 then (bif Nat.ble i 2216 then .alpha [1, 2] [2, 3, 9, 12, 13, 15]
 else (bif Nat.ble i 2217 then .alpha [1, 2] [2, 3, 9, 12, 13, 16]
 else .alpha [1, 2] [2, 3, 9, 12, 15, 16]))
 else (bif Nat.ble i 2219 then .alpha [1, 2] [2, 3, 11, 12, 13, 15]
 else (bif Nat.ble i 2220 then .alpha [1, 2] [2, 3, 11, 12, 13, 16]
 else .alpha [1, 2] [2, 4, 9, 11, 13, 15])))
 else (bif Nat.ble i 2224 then (bif Nat.ble i 2222 then .alpha [1, 2] [2, 4, 9, 11, 13, 16]
 else (bif Nat.ble i 2223 then .alpha [1, 2] [2, 4, 9, 11, 14, 16]
 else .alpha [1, 2] [2, 4, 9, 11, 15, 16]))
 else (bif Nat.ble i 2225 then .alpha [1, 2] [2, 4, 9, 12, 13, 15]
 else (bif Nat.ble i 2226 then .alpha [1, 2] [2, 4, 9, 12, 14, 16]
 else .alpha [1, 2] [2, 4, 9, 12, 15, 16]))))
 else (bif Nat.ble i 2233 then (bif Nat.ble i 2230 then (bif Nat.ble i 2228 then .alpha [1, 2] [2, 4, 10, 12, 13, 16]
 else (bif Nat.ble i 2229 then .alpha [1, 2] [2, 4, 10, 12, 15, 16]
 else .alpha [1, 2] [2, 4, 11, 12, 13, 14]))
 else (bif Nat.ble i 2231 then .alpha [1, 2] [2, 4, 11, 12, 13, 15]
 else (bif Nat.ble i 2232 then .alpha [1, 2] [2, 4, 11, 12, 13, 16]
 else .alpha [1, 2] [2, 4, 11, 12, 14, 15])))
 else (bif Nat.ble i 2236 then (bif Nat.ble i 2234 then .alpha [1, 2] [2, 4, 11, 12, 14, 16]
 else (bif Nat.ble i 2235 then .alpha [1, 2] [2, 4, 11, 12, 15, 16]
 else .alpha [1, 2] [2, 9, 10, 12, 13, 16]))
 else (bif Nat.ble i 2237 then .alpha [1, 2] [2, 9, 11, 12, 13, 15]
 else (bif Nat.ble i 2238 then .alpha [1, 2] [2, 9, 11, 12, 13, 16]
 else .alpha [1, 2] [2, 9, 11, 12, 14, 16]))))))

private def why192 (i : Nat) : Reason :=
 (bif Nat.ble i 2263 then (bif Nat.ble i 2251 then (bif Nat.ble i 2245 then (bif Nat.ble i 2242 then (bif Nat.ble i 2240 then .alpha [1, 2] [2, 9, 11, 12, 15, 16]
 else (bif Nat.ble i 2241 then .alpha [1, 2] [2, 9, 12, 13, 14, 16]
 else .alpha [1, 2] [2, 9, 12, 13, 15, 16]))
 else (bif Nat.ble i 2243 then .alpha [1, 2] [2, 10, 12, 13, 15, 16]
 else (bif Nat.ble i 2244 then .alpha [1, 2] [3, 4, 10, 11, 14, 16]
 else .alpha [1, 2] [3, 4, 10, 11, 15, 16])))
 else (bif Nat.ble i 2248 then (bif Nat.ble i 2246 then .alpha [1, 2] [3, 4, 10, 12, 14, 15]
 else (bif Nat.ble i 2247 then .alpha [1, 2] [3, 4, 10, 12, 14, 16]
 else .alpha [1, 2] [3, 4, 10, 12, 15, 16]))
 else (bif Nat.ble i 2249 then .alpha [1, 2] [3, 4, 11, 12, 14, 15]
 else (bif Nat.ble i 2250 then .alpha [1, 2] [3, 4, 11, 12, 14, 16]
 else .alpha [1, 2] [3, 4, 11, 12, 15, 16]))))
 else (bif Nat.ble i 2257 then (bif Nat.ble i 2254 then (bif Nat.ble i 2252 then .alpha [1, 2] [3, 9, 11, 12, 14, 16]
 else (bif Nat.ble i 2253 then .alpha [1, 2] [3, 10, 11, 12, 13, 15]
 else .alpha [1, 2] [3, 10, 11, 12, 13, 16]))
 else (bif Nat.ble i 2255 then .alpha [1, 2] [3, 10, 11, 12, 14, 16]
 else (bif Nat.ble i 2256 then .alpha [1, 2] [3, 10, 11, 12, 15, 16]
 else .alpha [1, 2] [3, 10, 11, 14, 15, 16])))
 else (bif Nat.ble i 2260 then (bif Nat.ble i 2258 then .alpha [1, 2] [3, 10, 12, 13, 15, 16]
 else (bif Nat.ble i 2259 then .alpha [1, 2] [3, 10, 12, 14, 15, 16]
 else .alpha [1, 2] [3, 11, 12, 14, 15, 16]))
 else (bif Nat.ble i 2261 then .alpha [1, 2] [4, 9, 11, 12, 13, 15]
 else (bif Nat.ble i 2262 then .alpha [1, 2] [4, 9, 11, 12, 13, 16]
 else .alpha [1, 2] [4, 9, 11, 12, 14, 15])))))
 else (bif Nat.ble i 2275 then (bif Nat.ble i 2269 then (bif Nat.ble i 2266 then (bif Nat.ble i 2264 then .alpha [1, 2] [4, 9, 11, 12, 14, 16]
 else (bif Nat.ble i 2265 then .alpha [1, 2] [4, 9, 11, 12, 15, 16]
 else .alpha [1, 2] [4, 9, 11, 13, 15, 16]))
 else (bif Nat.ble i 2267 then .alpha [1, 2] [4, 9, 11, 14, 15, 16]
 else (bif Nat.ble i 2268 then .alpha [1, 2] [4, 9, 12, 13, 14, 16]
 else .alpha [1, 2] [4, 10, 11, 12, 14, 15])))
 else (bif Nat.ble i 2272 then (bif Nat.ble i 2270 then .alpha [1, 2] [4, 10, 11, 12, 15, 16]
 else (bif Nat.ble i 2271 then .alpha [1, 2] [4, 10, 11, 13, 15, 16]
 else .alpha [1, 2] [4, 10, 11, 14, 15, 16]))
 else (bif Nat.ble i 2273 then .alpha [1, 2] [4, 11, 12, 13, 15, 16]
 else (bif Nat.ble i 2274 then .alpha [1, 2] [4, 11, 12, 14, 15, 16]
 else .alpha [1, 2] [9, 11, 12, 14, 15, 16]))))
 else (bif Nat.ble i 2281 then (bif Nat.ble i 2278 then (bif Nat.ble i 2276 then .alpha [1, 2] [10, 11, 12, 13, 14, 16]
 else (bif Nat.ble i 2277 then .alpha [1, 2] [10, 11, 12, 13, 15, 16]
 else .alpha [1, 2] [11, 12, 13, 14, 15, 16]))
 else (bif Nat.ble i 2279 then .alpha [1, 3] [0, 1, 9, 10, 17, 18]
 else (bif Nat.ble i 2280 then .alpha [1, 3] [0, 2, 9, 10, 17, 18]
 else .alpha [1, 3] [0, 2, 9, 11, 17, 18])))
 else (bif Nat.ble i 2284 then (bif Nat.ble i 2282 then .alpha [1, 3] [0, 2, 9, 11, 17, 19]
 else (bif Nat.ble i 2283 then .alpha [1, 3] [0, 2, 9, 11, 18, 19]
 else .alpha [1, 3] [0, 3, 9, 11, 17, 18]))
 else (bif Nat.ble i 2285 then .alpha [1, 3] [0, 3, 10, 11, 17, 18]
 else (bif Nat.ble i 2286 then .alpha [1, 3] [0, 3, 10, 11, 17, 19]
 else .alpha [1, 3] [0, 3, 10, 11, 18, 19]))))))

private def why240 (i : Nat) : Reason :=
 (bif Nat.ble i 2311 then (bif Nat.ble i 2299 then (bif Nat.ble i 2293 then (bif Nat.ble i 2290 then (bif Nat.ble i 2288 then .alpha [1, 3] [0, 4, 9, 11, 17, 18]
 else (bif Nat.ble i 2289 then .alpha [1, 3] [0, 4, 9, 11, 18, 19]
 else .alpha [1, 3] [0, 4, 10, 11, 17, 18]))
 else (bif Nat.ble i 2291 then .alpha [1, 3] [0, 4, 10, 11, 17, 19]
 else (bif Nat.ble i 2292 then .alpha [1, 3] [0, 4, 10, 11, 18, 19]
 else .alpha [1, 3] [0, 9, 10, 11, 17, 18])))
 else (bif Nat.ble i 2296 then (bif Nat.ble i 2294 then .alpha [1, 3] [0, 9, 10, 11, 17, 19]
 else (bif Nat.ble i 2295 then .alpha [1, 3] [0, 9, 10, 11, 18, 19]
 else .alpha [1, 3] [0, 9, 10, 17, 18, 19]))
 else (bif Nat.ble i 2297 then .alpha [1, 3] [0, 9, 11, 17, 18, 19]
 else (bif Nat.ble i 2298 then .alpha [1, 3] [0, 10, 11, 17, 18, 19]
 else .alpha [1, 3] [1, 2, 9, 12, 17, 19]))))
 else (bif Nat.ble i 2305 then (bif Nat.ble i 2302 then (bif Nat.ble i 2300 then .alpha [1, 3] [1, 2, 9, 12, 17, 20]
 else (bif Nat.ble i 2301 then .alpha [1, 3] [1, 2, 9, 12, 19, 20]
 else .alpha [1, 3] [1, 3, 9, 12, 17, 18]))
 else (bif Nat.ble i 2303 then .alpha [1, 3] [1, 3, 9, 12, 17, 20]
 else (bif Nat.ble i 2304 then .alpha [1, 3] [1, 3, 9, 12, 18, 19]
 else .alpha [1, 3] [1, 3, 9, 12, 18, 20])))
 else (bif Nat.ble i 2308 then (bif Nat.ble i 2306 then .alpha [1, 3] [1, 3, 9, 12, 19, 20]
 else (bif Nat.ble i 2307 then .alpha [1, 3] [1, 3, 10, 12, 17, 18]
 else .alpha [1, 3] [1, 3, 10, 12, 17, 19]))
 else (bif Nat.ble i 2309 then .alpha [1, 3] [1, 3, 10, 12, 17, 20]
 else (bif Nat.ble i 2310 then .alpha [1, 3] [1, 3, 10, 12, 18, 19]
 else .alpha [1, 3] [1, 3, 10, 12, 18, 20])))))
 else (bif Nat.ble i 2323 then (bif Nat.ble i 2317 then (bif Nat.ble i 2314 then (bif Nat.ble i 2312 then .alpha [1, 3] [1, 3, 10, 12, 19, 20]
 else (bif Nat.ble i 2313 then .alpha [1, 3] [1, 4, 9, 12, 17, 18]
 else .alpha [1, 3] [1, 4, 9, 12, 17, 20]))
 else (bif Nat.ble i 2315 then .alpha [1, 3] [1, 4, 9, 12, 18, 20]
 else (bif Nat.ble i 2316 then .alpha [1, 3] [1, 4, 10, 12, 17, 18]
 else .alpha [1, 3] [1, 4, 10, 12, 17, 20])))
 else (bif Nat.ble i 2320 then (bif Nat.ble i 2318 then .alpha [1, 3] [1, 4, 10, 12, 18, 20]
 else (bif Nat.ble i 2319 then .alpha [1, 3] [1, 9, 10, 12, 17, 19]
 else .alpha [1, 3] [1, 9, 10, 12, 17, 20]))
 else (bif Nat.ble i 2321 then .alpha [1, 3] [1, 9, 10, 12, 18, 19]
 else (bif Nat.ble i 2322 then .alpha [1, 3] [1, 9, 10, 12, 18, 20]
 else .alpha [1, 3] [1, 9, 10, 12, 19, 20]))))
 else (bif Nat.ble i 2329 then (bif Nat.ble i 2326 then (bif Nat.ble i 2324 then .alpha [1, 3] [1, 9, 10, 17, 18, 19]
 else (bif Nat.ble i 2325 then .alpha [1, 3] [1, 9, 10, 17, 19, 20]
 else .alpha [1, 3] [1, 9, 12, 17, 18, 19]))
 else (bif Nat.ble i 2327 then .alpha [1, 3] [1, 9, 12, 17, 19, 20]
 else (bif Nat.ble i 2328 then .alpha [1, 3] [1, 10, 12, 17, 18, 19]
 else .alpha [1, 3] [1, 10, 12, 17, 18, 20])))
 else (bif Nat.ble i 2332 then (bif Nat.ble i 2330 then .alpha [1, 3] [1, 10, 12, 17, 19, 20]
 else (bif Nat.ble i 2331 then .alpha [1, 3] [2, 3, 9, 11, 17, 20]
 else .alpha [1, 3] [2, 3, 9, 11, 18, 20]))
 else (bif Nat.ble i 2333 then .alpha [1, 3] [2, 3, 9, 11, 19, 20]
 else (bif Nat.ble i 2334 then .alpha [1, 3] [2, 3, 9, 12, 17, 19]
 else .alpha [1, 3] [2, 3, 9, 12, 17, 20]))))))

private def why288 (i : Nat) : Reason :=
 (bif Nat.ble i 2359 then (bif Nat.ble i 2347 then (bif Nat.ble i 2341 then (bif Nat.ble i 2338 then (bif Nat.ble i 2336 then .alpha [1, 3] [2, 3, 9, 12, 18, 20]
 else (bif Nat.ble i 2337 then .alpha [1, 3] [2, 3, 9, 12, 19, 20]
 else .alpha [1, 3] [2, 3, 11, 12, 17, 19]))
 else (bif Nat.ble i 2339 then .alpha [1, 3] [2, 3, 11, 12, 17, 20]
 else (bif Nat.ble i 2340 then .alpha [1, 3] [2, 3, 11, 12, 18, 19]
 else .alpha [1, 3] [2, 3, 11, 12, 18, 20])))
 else (bif Nat.ble i 2344 then (bif Nat.ble i 2342 then .alpha [1, 3] [2, 3, 11, 12, 19, 20]
 else (bif Nat.ble i 2343 then .alpha [1, 3] [2, 4, 9, 11, 17, 20]
 else .alpha [1, 3] [2, 4, 9, 11, 18, 20]))
 else (bif Nat.ble i 2345 then .alpha [1, 3] [2, 4, 9, 11, 19, 20]
 else (bif Nat.ble i 2346 then .alpha [1, 3] [2, 4, 9, 12, 17, 19]
 else .alpha [1, 3] [2, 4, 9, 12, 17, 20]))))
 else (bif Nat.ble i 2353 then (bif Nat.ble i 2350 then (bif Nat.ble i 2348 then .alpha [1, 3] [2, 4, 9, 12, 18, 19]
 else (bif Nat.ble i 2349 then .alpha [1, 3] [2, 4, 9, 12, 18, 20]
 else .alpha [1, 3] [2, 4, 9, 12, 19, 20]))
 else (bif Nat.ble i 2351 then .alpha [1, 3] [2, 4, 10, 12, 17, 20]
 else (bif Nat.ble i 2352 then .alpha [1, 3] [2, 4, 10, 12, 18, 19]
 else .alpha [1, 3] [2, 4, 10, 12, 19, 20])))
 else (bif Nat.ble i 2356 then (bif Nat.ble i 2354 then .alpha [1, 3] [2, 4, 11, 12, 17, 18]
 else (bif Nat.ble i 2355 then .alpha [1, 3] [2, 4, 11, 12, 17, 19]
 else .alpha [1, 3] [2, 4, 11, 12, 17, 20]))
 else (bif Nat.ble i 2357 then .alpha [1, 3] [2, 4, 11, 12, 18, 19]
 else (bif Nat.ble i 2358 then .alpha [1, 3] [2, 4, 11, 12, 18, 20]
 else .alpha [1, 3] [2, 4, 11, 12, 19, 20])))))
 else (bif Nat.ble i 2371 then (bif Nat.ble i 2365 then (bif Nat.ble i 2362 then (bif Nat.ble i 2360 then .alpha [1, 3] [2, 9, 10, 12, 19, 20]
 else (bif Nat.ble i 2361 then .alpha [1, 3] [2, 9, 10, 17, 18, 19]
 else .alpha [1, 3] [2, 9, 11, 12, 17, 19]))
 else (bif Nat.ble i 2363 then .alpha [1, 3] [2, 9, 11, 12, 17, 20]
 else (bif Nat.ble i 2364 then .alpha [1, 3] [2, 9, 11, 12, 18, 19]
 else .alpha [1, 3] [2, 9, 11, 12, 18, 20])))
 else (bif Nat.ble i 2368 then (bif Nat.ble i 2366 then .alpha [1, 3] [2, 9, 11, 12, 19, 20]
 else (bif Nat.ble i 2367 then .alpha [1, 3] [2, 9, 11, 17, 18, 19]
 else .alpha [1, 3] [2, 9, 11, 17, 19, 20]))
 else (bif Nat.ble i 2369 then .alpha [1, 3] [2, 9, 12, 17, 18, 20]
 else (bif Nat.ble i 2370 then .alpha [1, 3] [2, 9, 12, 17, 19, 20]
 else .alpha [1, 3] [2, 10, 12, 17, 19, 20]))))
 else (bif Nat.ble i 2377 then (bif Nat.ble i 2374 then (bif Nat.ble i 2372 then .alpha [1, 3] [2, 11, 12, 17, 19, 20]
 else (bif Nat.ble i 2373 then .alpha [1, 3] [2, 11, 12, 18, 19, 20]
 else .alpha [1, 3] [3, 4, 10, 11, 18, 19]))
 else (bif Nat.ble i 2375 then .alpha [1, 3] [3, 4, 10, 11, 18, 20]
 else (bif Nat.ble i 2376 then .alpha [1, 3] [3, 4, 10, 11, 19, 20]
 else .alpha [1, 3] [3, 4, 10, 12, 17, 19])))
 else (bif Nat.ble i 2380 then (bif Nat.ble i 2378 then .alpha [1, 3] [3, 4, 10, 12, 18, 19]
 else (bif Nat.ble i 2379 then .alpha [1, 3] [3, 4, 10, 12, 18, 20]
 else .alpha [1, 3] [3, 4, 10, 12, 19, 20]))
 else (bif Nat.ble i 2381 then .alpha [1, 3] [3, 4, 11, 12, 17, 19]
 else (bif Nat.ble i 2382 then .alpha [1, 3] [3, 4, 11, 12, 18, 19]
 else .alpha [1, 3] [3, 4, 11, 12, 18, 20]))))))

private def why336 (i : Nat) : Reason :=
 (bif Nat.ble i 2407 then (bif Nat.ble i 2395 then (bif Nat.ble i 2389 then (bif Nat.ble i 2386 then (bif Nat.ble i 2384 then .alpha [1, 3] [3, 4, 11, 12, 19, 20]
 else (bif Nat.ble i 2385 then .alpha [1, 3] [3, 9, 11, 12, 19, 20]
 else .alpha [1, 3] [3, 9, 11, 17, 18, 20]))
 else (bif Nat.ble i 2387 then .alpha [1, 3] [3, 9, 11, 18, 19, 20]
 else (bif Nat.ble i 2388 then .alpha [1, 3] [3, 9, 12, 17, 18, 20]
 else .alpha [1, 3] [3, 9, 12, 18, 19, 20])))
 else (bif Nat.ble i 2392 then (bif Nat.ble i 2390 then .alpha [1, 3] [3, 10, 11, 12, 17, 19]
 else (bif Nat.ble i 2391 then .alpha [1, 3] [3, 10, 11, 12, 17, 20]
 else .alpha [1, 3] [3, 10, 11, 12, 18, 19]))
 else (bif Nat.ble i 2393 then .alpha [1, 3] [3, 10, 11, 12, 18, 20]
 else (bif Nat.ble i 2394 then .alpha [1, 3] [3, 10, 11, 12, 19, 20]
 else .alpha [1, 3] [3, 10, 11, 17, 18, 20]))))
 else (bif Nat.ble i 2401 then (bif Nat.ble i 2398 then (bif Nat.ble i 2396 then .alpha [1, 3] [3, 10, 11, 17, 19, 20]
 else (bif Nat.ble i 2397 then .alpha [1, 3] [3, 10, 11, 18, 19, 20]
 else .alpha [1, 3] [3, 10, 12, 17, 19, 20]))
 else (bif Nat.ble i 2399 then .alpha [1, 3] [3, 10, 12, 18, 19, 20]
 else (bif Nat.ble i 2400 then .alpha [1, 3] [3, 11, 12, 18, 19, 20]
 else .alpha [1, 3] [4, 9, 11, 12, 17, 20])))
 else (bif Nat.ble i 2404 then (bif Nat.ble i 2402 then .alpha [1, 3] [4, 9, 11, 12, 18, 19]
 else (bif Nat.ble i 2403 then .alpha [1, 3] [4, 9, 11, 12, 18, 20]
 else .alpha [1, 3] [4, 9, 11, 12, 19, 20]))
 else (bif Nat.ble i 2405 then .alpha [1, 3] [4, 9, 11, 17, 18, 20]
 else (bif Nat.ble i 2406 then .alpha [1, 3] [4, 9, 11, 18, 19, 20]
 else .alpha [1, 3] [4, 9, 12, 17, 18, 20])))))
 else (bif Nat.ble i 2419 then (bif Nat.ble i 2413 then (bif Nat.ble i 2410 then (bif Nat.ble i 2408 then .alpha [1, 3] [4, 9, 12, 18, 19, 20]
 else (bif Nat.ble i 2409 then .alpha [1, 3] [4, 10, 11, 12, 17, 20]
 else .alpha [1, 3] [4, 10, 11, 12, 18, 19]))
 else (bif Nat.ble i 2411 then .alpha [1, 3] [4, 10, 11, 12, 18, 20]
 else (bif Nat.ble i 2412 then .alpha [1, 3] [4, 10, 11, 12, 19, 20]
 else .alpha [1, 3] [4, 10, 11, 17, 18, 19])))
 else (bif Nat.ble i 2416 then (bif Nat.ble i 2414 then .alpha [1, 3] [4, 10, 11, 17, 18, 20]
 else (bif Nat.ble i 2415 then .alpha [1, 3] [4, 10, 11, 17, 19, 20]
 else .alpha [1, 3] [4, 10, 11, 18, 19, 20]))
 else (bif Nat.ble i 2417 then .alpha [1, 3] [4, 10, 12, 17, 18, 20]
 else (bif Nat.ble i 2418 then .alpha [1, 3] [4, 11, 12, 17, 18, 20]
 else .alpha [1, 3] [4, 11, 12, 17, 19, 20]))))
 else (bif Nat.ble i 2425 then (bif Nat.ble i 2422 then (bif Nat.ble i 2420 then .alpha [1, 3] [4, 11, 12, 18, 19, 20]
 else (bif Nat.ble i 2421 then .alpha [1, 3] [9, 10, 11, 12, 18, 20]
 else .alpha [1, 3] [9, 10, 11, 12, 19, 20]))
 else (bif Nat.ble i 2423 then .alpha [1, 3] [9, 11, 12, 18, 19, 20]
 else (bif Nat.ble i 2424 then .alpha [1, 3] [9, 11, 17, 18, 19, 20]
 else .alpha [1, 3] [10, 11, 17, 18, 19, 20])))
 else (bif Nat.ble i 2428 then (bif Nat.ble i 2426 then .alpha [1, 4] [0, 1, 9, 10, 21, 22]
 else (bif Nat.ble i 2427 then .alpha [1, 4] [0, 2, 9, 10, 21, 22]
 else .alpha [1, 4] [0, 2, 9, 11, 21, 22]))
 else (bif Nat.ble i 2429 then .alpha [1, 4] [0, 2, 9, 11, 21, 23]
 else (bif Nat.ble i 2430 then .alpha [1, 4] [0, 2, 9, 11, 22, 23]
 else .alpha [1, 4] [0, 3, 9, 11, 21, 22]))))))

private def why384 (i : Nat) : Reason :=
 (bif Nat.ble i 2455 then (bif Nat.ble i 2443 then (bif Nat.ble i 2437 then (bif Nat.ble i 2434 then (bif Nat.ble i 2432 then .alpha [1, 4] [0, 3, 10, 11, 21, 22]
 else (bif Nat.ble i 2433 then .alpha [1, 4] [0, 3, 10, 11, 21, 23]
 else .alpha [1, 4] [0, 3, 10, 11, 22, 23]))
 else (bif Nat.ble i 2435 then .alpha [1, 4] [0, 4, 9, 11, 21, 22]
 else (bif Nat.ble i 2436 then .alpha [1, 4] [0, 4, 10, 11, 21, 22]
 else .alpha [1, 4] [0, 9, 10, 11, 21, 22])))
 else (bif Nat.ble i 2440 then (bif Nat.ble i 2438 then .alpha [1, 4] [0, 9, 11, 21, 22, 23]
 else (bif Nat.ble i 2439 then .alpha [1, 4] [0, 10, 11, 21, 22, 23]
 else .alpha [1, 4] [1, 2, 9, 12, 21, 22]))
 else (bif Nat.ble i 2441 then .alpha [1, 4] [1, 2, 9, 12, 21, 23]
 else (bif Nat.ble i 2442 then .alpha [1, 4] [1, 2, 9, 12, 21, 24]
 else .alpha [1, 4] [1, 2, 9, 12, 22, 23]))))
 else (bif Nat.ble i 2449 then (bif Nat.ble i 2446 then (bif Nat.ble i 2444 then .alpha [1, 4] [1, 2, 9, 12, 23, 24]
 else (bif Nat.ble i 2445 then .alpha [1, 4] [1, 3, 9, 12, 21, 23]
 else .alpha [1, 4] [1, 3, 9, 12, 21, 24]))
 else (bif Nat.ble i 2447 then .alpha [1, 4] [1, 3, 9, 12, 22, 23]
 else (bif Nat.ble i 2448 then .alpha [1, 4] [1, 3, 9, 12, 23, 24]
 else .alpha [1, 4] [1, 3, 10, 12, 21, 22])))
 else (bif Nat.ble i 2452 then (bif Nat.ble i 2450 then .alpha [1, 4] [1, 3, 10, 12, 21, 23]
 else (bif Nat.ble i 2451 then .alpha [1, 4] [1, 3, 10, 12, 21, 24]
 else .alpha [1, 4] [1, 3, 10, 12, 22, 23]))
 else (bif Nat.ble i 2453 then .alpha [1, 4] [1, 3, 10, 12, 22, 24]
 else (bif Nat.ble i 2454 then .alpha [1, 4] [1, 3, 10, 12, 23, 24]
 else .alpha [1, 4] [1, 4, 9, 12, 22, 23])))))
 else (bif Nat.ble i 2467 then (bif Nat.ble i 2461 then (bif Nat.ble i 2458 then (bif Nat.ble i 2456 then .alpha [1, 4] [1, 4, 9, 12, 23, 24]
 else (bif Nat.ble i 2457 then .alpha [1, 4] [1, 4, 10, 12, 21, 23]
 else .alpha [1, 4] [1, 4, 10, 12, 21, 24]))
 else (bif Nat.ble i 2459 then .alpha [1, 4] [1, 4, 10, 12, 22, 23]
 else (bif Nat.ble i 2460 then .alpha [1, 4] [1, 4, 10, 12, 23, 24]
 else .alpha [1, 4] [1, 9, 10, 12, 21, 22])))
 else (bif Nat.ble i 2464 then (bif Nat.ble i 2462 then .alpha [1, 4] [1, 9, 10, 12, 21, 23]
 else (bif Nat.ble i 2463 then .alpha [1, 4] [1, 9, 10, 12, 21, 24]
 else .alpha [1, 4] [1, 9, 10, 12, 22, 23]))
 else (bif Nat.ble i 2465 then .alpha [1, 4] [1, 9, 10, 12, 23, 24]
 else (bif Nat.ble i 2466 then .alpha [1, 4] [1, 9, 10, 21, 22, 23]
 else .alpha [1, 4] [1, 9, 10, 21, 23, 24]))))
 else (bif Nat.ble i 2473 then (bif Nat.ble i 2470 then (bif Nat.ble i 2468 then .alpha [1, 4] [1, 9, 12, 21, 22, 23]
 else (bif Nat.ble i 2469 then .alpha [1, 4] [1, 9, 12, 21, 23, 24]
 else .alpha [1, 4] [1, 9, 12, 22, 23, 24]))
 else (bif Nat.ble i 2471 then .alpha [1, 4] [1, 10, 12, 21, 22, 23]
 else (bif Nat.ble i 2472 then .alpha [1, 4] [1, 10, 12, 21, 23, 24]
 else .alpha [1, 4] [1, 10, 12, 22, 23, 24])))
 else (bif Nat.ble i 2476 then (bif Nat.ble i 2474 then .alpha [1, 4] [2, 3, 11, 12, 21, 24]
 else (bif Nat.ble i 2475 then .alpha [1, 4] [2, 3, 11, 12, 22, 23]
 else .alpha [1, 4] [2, 3, 11, 12, 22, 24]))
 else (bif Nat.ble i 2477 then .alpha [1, 4] [2, 4, 9, 11, 22, 23]
 else (bif Nat.ble i 2478 then .alpha [1, 4] [2, 4, 9, 11, 22, 24]
 else .alpha [1, 4] [2, 4, 9, 11, 23, 24]))))))

private def why432 (i : Nat) : Reason :=
 (bif Nat.ble i 2503 then (bif Nat.ble i 2491 then (bif Nat.ble i 2485 then (bif Nat.ble i 2482 then (bif Nat.ble i 2480 then .alpha [1, 4] [2, 4, 9, 12, 21, 23]
 else (bif Nat.ble i 2481 then .alpha [1, 4] [2, 4, 9, 12, 21, 24]
 else .alpha [1, 4] [2, 4, 9, 12, 22, 23]))
 else (bif Nat.ble i 2483 then .alpha [1, 4] [2, 4, 9, 12, 22, 24]
 else (bif Nat.ble i 2484 then .alpha [1, 4] [2, 4, 9, 12, 23, 24]
 else .alpha [1, 4] [2, 4, 10, 12, 21, 24])))
 else (bif Nat.ble i 2488 then (bif Nat.ble i 2486 then .alpha [1, 4] [2, 4, 10, 12, 22, 23]
 else (bif Nat.ble i 2487 then .alpha [1, 4] [2, 4, 10, 12, 23, 24]
 else .alpha [1, 4] [2, 4, 11, 12, 21, 23]))
 else (bif Nat.ble i 2489 then .alpha [1, 4] [2, 4, 11, 12, 21, 24]
 else (bif Nat.ble i 2490 then .alpha [1, 4] [2, 4, 11, 12, 22, 23]
 else .alpha [1, 4] [2, 4, 11, 12, 22, 24]))))
 else (bif Nat.ble i 2497 then (bif Nat.ble i 2494 then (bif Nat.ble i 2492 then .alpha [1, 4] [2, 4, 11, 12, 23, 24]
 else (bif Nat.ble i 2493 then .alpha [1, 4] [2, 9, 10, 12, 21, 24]
 else .alpha [1, 4] [2, 9, 10, 12, 22, 24]))
 else (bif Nat.ble i 2495 then .alpha [1, 4] [2, 9, 10, 12, 23, 24]
 else (bif Nat.ble i 2496 then .alpha [1, 4] [2, 9, 11, 12, 21, 23]
 else .alpha [1, 4] [2, 9, 11, 12, 21, 24])))
 else (bif Nat.ble i 2500 then (bif Nat.ble i 2498 then .alpha [1, 4] [2, 9, 11, 12, 22, 23]
 else (bif Nat.ble i 2499 then .alpha [1, 4] [2, 9, 11, 12, 22, 24]
 else .alpha [1, 4] [2, 9, 11, 12, 23, 24]))
 else (bif Nat.ble i 2501 then .alpha [1, 4] [2, 9, 11, 21, 22, 23]
 else (bif Nat.ble i 2502 then .alpha [1, 4] [2, 9, 11, 21, 22, 24]
 else .alpha [1, 4] [2, 9, 11, 21, 23, 24])))))
 else (bif Nat.ble i 2515 then (bif Nat.ble i 2509 then (bif Nat.ble i 2506 then (bif Nat.ble i 2504 then .alpha [1, 4] [2, 9, 11, 22, 23, 24]
 else (bif Nat.ble i 2505 then .alpha [1, 4] [2, 9, 12, 21, 22, 24]
 else .alpha [1, 4] [2, 9, 12, 21, 23, 24]))
 else (bif Nat.ble i 2507 then .alpha [1, 4] [2, 10, 12, 21, 23, 24]
 else (bif Nat.ble i 2508 then .alpha [1, 4] [2, 11, 12, 21, 23, 24]
 else .alpha [1, 4] [2, 11, 12, 22, 23, 24])))
 else (bif Nat.ble i 2512 then (bif Nat.ble i 2510 then .alpha [1, 4] [3, 4, 10, 11, 22, 23]
 else (bif Nat.ble i 2511 then .alpha [1, 4] [3, 4, 10, 11, 22, 24]
 else .alpha [1, 4] [3, 4, 10, 11, 23, 24]))
 else (bif Nat.ble i 2513 then .alpha [1, 4] [3, 4, 10, 12, 21, 22]
 else (bif Nat.ble i 2514 then .alpha [1, 4] [3, 4, 10, 12, 21, 23]
 else .alpha [1, 4] [3, 4, 10, 12, 21, 24]))))
 else (bif Nat.ble i 2521 then (bif Nat.ble i 2518 then (bif Nat.ble i 2516 then .alpha [1, 4] [3, 4, 10, 12, 22, 23]
 else (bif Nat.ble i 2517 then .alpha [1, 4] [3, 4, 10, 12, 22, 24]
 else .alpha [1, 4] [3, 4, 10, 12, 23, 24]))
 else (bif Nat.ble i 2519 then .alpha [1, 4] [3, 4, 11, 12, 21, 23]
 else (bif Nat.ble i 2520 then .alpha [1, 4] [3, 4, 11, 12, 22, 23]
 else .alpha [1, 4] [3, 4, 11, 12, 22, 24])))
 else (bif Nat.ble i 2524 then (bif Nat.ble i 2522 then .alpha [1, 4] [3, 4, 11, 12, 23, 24]
 else (bif Nat.ble i 2523 then .alpha [1, 4] [3, 10, 11, 12, 21, 24]
 else .alpha [1, 4] [3, 10, 11, 12, 22, 23]))
 else (bif Nat.ble i 2525 then .alpha [1, 4] [3, 10, 11, 12, 22, 24]
 else (bif Nat.ble i 2526 then .alpha [1, 4] [3, 10, 11, 12, 23, 24]
 else .alpha [1, 4] [3, 10, 11, 21, 22, 24]))))))

private def why480 (i : Nat) : Reason :=
 (bif Nat.ble i 2551 then (bif Nat.ble i 2539 then (bif Nat.ble i 2533 then (bif Nat.ble i 2530 then (bif Nat.ble i 2528 then .alpha [1, 4] [3, 10, 11, 22, 23, 24]
 else (bif Nat.ble i 2529 then .alpha [1, 4] [3, 10, 12, 21, 22, 23]
 else .alpha [1, 4] [3, 10, 12, 21, 22, 24]))
 else (bif Nat.ble i 2531 then .alpha [1, 4] [3, 10, 12, 22, 23, 24]
 else (bif Nat.ble i 2532 then .alpha [1, 4] [3, 11, 12, 21, 22, 23]
 else .alpha [1, 4] [3, 11, 12, 22, 23, 24])))
 else (bif Nat.ble i 2536 then (bif Nat.ble i 2534 then .alpha [1, 4] [4, 9, 11, 12, 21, 24]
 else (bif Nat.ble i 2535 then .alpha [1, 4] [4, 9, 11, 12, 23, 24]
 else .alpha [1, 4] [4, 9, 11, 21, 22, 23]))
 else (bif Nat.ble i 2537 then .alpha [1, 4] [4, 9, 11, 21, 22, 24]
 else (bif Nat.ble i 2538 then .alpha [1, 4] [4, 10, 11, 12, 22, 24]
 else .alpha [1, 4] [4, 10, 11, 12, 23, 24]))))
 else (bif Nat.ble i 2545 then (bif Nat.ble i 2542 then (bif Nat.ble i 2540 then .alpha [1, 4] [4, 10, 11, 21, 22, 23]
 else (bif Nat.ble i 2541 then .alpha [1, 4] [4, 10, 11, 21, 22, 24]
 else .alpha [1, 4] [4, 10, 12, 22, 23, 24]))
 else (bif Nat.ble i 2543 then .alpha [1, 4] [4, 11, 12, 21, 23, 24]
 else (bif Nat.ble i 2544 then .alpha [1, 4] [4, 11, 12, 22, 23, 24]
 else .alpha [1, 4] [9, 10, 11, 21, 22, 24])))
 else (bif Nat.ble i 2548 then (bif Nat.ble i 2546 then .alpha [1, 4] [9, 11, 21, 22, 23, 24]
 else (bif Nat.ble i 2547 then .alpha [1, 4] [10, 11, 12, 22, 23, 24]
 else .alpha [1, 4] [10, 11, 21, 22, 23, 24]))
 else (bif Nat.ble i 2549 then .alpha [1, 5] [0, 1, 9, 10, 25, 26]
 else (bif Nat.ble i 2550 then .alpha [1, 5] [0, 2, 9, 10, 25, 26]
 else .alpha [1, 5] [0, 2, 9, 11, 25, 26])))))
 else (bif Nat.ble i 2563 then (bif Nat.ble i 2557 then (bif Nat.ble i 2554 then (bif Nat.ble i 2552 then .alpha [1, 5] [0, 2, 9, 11, 25, 27]
 else (bif Nat.ble i 2553 then .alpha [1, 5] [0, 2, 9, 11, 26, 27]
 else .alpha [1, 5] [0, 3, 9, 11, 25, 26]))
 else (bif Nat.ble i 2555 then .alpha [1, 5] [0, 3, 10, 11, 25, 26]
 else (bif Nat.ble i 2556 then .alpha [1, 5] [0, 4, 9, 11, 25, 26]
 else .alpha [1, 5] [0, 4, 10, 11, 25, 26])))
 else (bif Nat.ble i 2560 then (bif Nat.ble i 2558 then .alpha [1, 5] [0, 9, 10, 11, 25, 26]
 else (bif Nat.ble i 2559 then .alpha [1, 5] [0, 9, 10, 11, 25, 27]
 else .alpha [1, 5] [0, 9, 10, 11, 26, 27]))
 else (bif Nat.ble i 2561 then .alpha [1, 5] [0, 9, 10, 25, 26, 27]
 else (bif Nat.ble i 2562 then .alpha [1, 5] [0, 10, 11, 25, 26, 27]
 else .alpha [1, 5] [1, 2, 9, 12, 25, 27]))))
 else (bif Nat.ble i 2569 then (bif Nat.ble i 2566 then (bif Nat.ble i 2564 then .alpha [1, 5] [1, 2, 9, 12, 25, 28]
 else (bif Nat.ble i 2565 then .alpha [1, 5] [1, 2, 9, 12, 26, 27]
 else .alpha [1, 5] [1, 2, 9, 12, 27, 28]))
 else (bif Nat.ble i 2567 then .alpha [1, 5] [1, 3, 9, 12, 25, 26]
 else (bif Nat.ble i 2568 then .alpha [1, 5] [1, 3, 9, 12, 25, 27]
 else .alpha [1, 5] [1, 3, 9, 12, 25, 28])))
 else (bif Nat.ble i 2572 then (bif Nat.ble i 2570 then .alpha [1, 5] [1, 3, 9, 12, 26, 27]
 else (bif Nat.ble i 2571 then .alpha [1, 5] [1, 3, 9, 12, 27, 28]
 else .alpha [1, 5] [1, 3, 10, 12, 25, 27]))
 else (bif Nat.ble i 2573 then .alpha [1, 5] [1, 3, 10, 12, 25, 28]
 else (bif Nat.ble i 2574 then .alpha [1, 5] [1, 3, 10, 12, 26, 27]
 else .alpha [1, 5] [1, 3, 10, 12, 27, 28]))))))

private def why528 (i : Nat) : Reason :=
 (bif Nat.ble i 2599 then (bif Nat.ble i 2587 then (bif Nat.ble i 2581 then (bif Nat.ble i 2578 then (bif Nat.ble i 2576 then .alpha [1, 5] [1, 4, 9, 12, 25, 27]
 else (bif Nat.ble i 2577 then .alpha [1, 5] [1, 4, 9, 12, 25, 28]
 else .alpha [1, 5] [1, 4, 9, 12, 26, 27]))
 else (bif Nat.ble i 2579 then .alpha [1, 5] [1, 4, 10, 12, 25, 27]
 else (bif Nat.ble i 2580 then .alpha [1, 5] [1, 4, 10, 12, 26, 27]
 else .alpha [1, 5] [1, 9, 10, 12, 25, 27])))
 else (bif Nat.ble i 2584 then (bif Nat.ble i 2582 then .alpha [1, 5] [1, 9, 10, 12, 25, 28]
 else (bif Nat.ble i 2583 then .alpha [1, 5] [1, 9, 10, 12, 26, 27]
 else .alpha [1, 5] [1, 9, 10, 25, 26, 27]))
 else (bif Nat.ble i 2585 then .alpha [1, 5] [1, 9, 12, 25, 26, 27]
 else (bif Nat.ble i 2586 then .alpha [1, 5] [1, 9, 12, 25, 27, 28]
 else .alpha [1, 5] [1, 10, 12, 25, 27, 28]))))
 else (bif Nat.ble i 2593 then (bif Nat.ble i 2590 then (bif Nat.ble i 2588 then .alpha [1, 5] [2, 3, 9, 11, 25, 28]
 else (bif Nat.ble i 2589 then .alpha [1, 5] [2, 3, 9, 12, 25, 28]
 else .alpha [1, 5] [2, 3, 9, 12, 26, 28]))
 else (bif Nat.ble i 2591 then .alpha [1, 5] [2, 3, 11, 12, 25, 28]
 else (bif Nat.ble i 2592 then .alpha [1, 5] [2, 3, 11, 12, 26, 28]
 else .alpha [1, 5] [2, 3, 11, 12, 27, 28])))
 else (bif Nat.ble i 2596 then (bif Nat.ble i 2594 then .alpha [1, 5] [2, 4, 9, 11, 25, 28]
 else (bif Nat.ble i 2595 then .alpha [1, 5] [2, 4, 9, 11, 26, 28]
 else .alpha [1, 5] [2, 4, 9, 12, 25, 28]))
 else (bif Nat.ble i 2597 then .alpha [1, 5] [2, 4, 9, 12, 26, 27]
 else (bif Nat.ble i 2598 then .alpha [1, 5] [2, 4, 9, 12, 26, 28]
 else .alpha [1, 5] [2, 4, 9, 12, 27, 28])))))
 else (bif Nat.ble i 2611 then (bif Nat.ble i 2605 then (bif Nat.ble i 2602 then (bif Nat.ble i 2600 then .alpha [1, 5] [2, 4, 10, 12, 25, 27]
 else (bif Nat.ble i 2601 then .alpha [1, 5] [2, 4, 10, 12, 25, 28]
 else .alpha [1, 5] [2, 4, 10, 12, 27, 28]))
 else (bif Nat.ble i 2603 then .alpha [1, 5] [2, 4, 11, 12, 25, 28]
 else (bif Nat.ble i 2604 then .alpha [1, 5] [2, 4, 11, 12, 26, 27]
 else .alpha [1, 5] [2, 4, 11, 12, 26, 28])))
 else (bif Nat.ble i 2608 then (bif Nat.ble i 2606 then .alpha [1, 5] [2, 4, 11, 12, 27, 28]
 else (bif Nat.ble i 2607 then .alpha [1, 5] [2, 9, 10, 12, 25, 27]
 else .alpha [1, 5] [2, 9, 11, 12, 25, 26]))
 else (bif Nat.ble i 2609 then .alpha [1, 5] [2, 9, 11, 12, 25, 27]
 else (bif Nat.ble i 2610 then .alpha [1, 5] [2, 9, 11, 12, 25, 28]
 else .alpha [1, 5] [2, 9, 11, 12, 26, 27]))))
 else (bif Nat.ble i 2617 then (bif Nat.ble i 2614 then (bif Nat.ble i 2612 then .alpha [1, 5] [2, 9, 11, 12, 26, 28]
 else (bif Nat.ble i 2613 then .alpha [1, 5] [2, 9, 11, 12, 27, 28]
 else .alpha [1, 5] [2, 9, 11, 25, 26, 28]))
 else (bif Nat.ble i 2615 then .alpha [1, 5] [2, 10, 12, 25, 26, 27]
 else (bif Nat.ble i 2616 then .alpha [1, 5] [2, 10, 12, 25, 27, 28]
 else .alpha [1, 5] [2, 11, 12, 25, 26, 28])))
 else (bif Nat.ble i 2620 then (bif Nat.ble i 2618 then .alpha [1, 5] [2, 11, 12, 25, 27, 28]
 else (bif Nat.ble i 2619 then .alpha [1, 5] [2, 11, 12, 26, 27, 28]
 else .alpha [1, 5] [3, 4, 10, 12, 26, 27]))
 else (bif Nat.ble i 2621 then .alpha [1, 5] [3, 4, 10, 12, 27, 28]
 else (bif Nat.ble i 2622 then .alpha [1, 5] [3, 4, 11, 12, 25, 27]
 else .alpha [1, 5] [3, 4, 11, 12, 25, 28]))))))

private def why576 (i : Nat) : Reason :=
 (bif Nat.ble i 2647 then (bif Nat.ble i 2635 then (bif Nat.ble i 2629 then (bif Nat.ble i 2626 then (bif Nat.ble i 2624 then .alpha [1, 5] [3, 4, 11, 12, 26, 27]
 else (bif Nat.ble i 2625 then .alpha [1, 5] [3, 4, 11, 12, 26, 28]
 else .alpha [1, 5] [3, 4, 11, 12, 27, 28]))
 else (bif Nat.ble i 2627 then .alpha [1, 5] [3, 9, 11, 12, 26, 27]
 else (bif Nat.ble i 2628 then .alpha [1, 5] [3, 9, 11, 12, 26, 28]
 else .alpha [1, 5] [3, 9, 11, 12, 27, 28])))
 else (bif Nat.ble i 2632 then (bif Nat.ble i 2630 then .alpha [1, 5] [3, 9, 12, 25, 27, 28]
 else (bif Nat.ble i 2631 then .alpha [1, 5] [3, 10, 11, 12, 25, 28]
 else .alpha [1, 5] [3, 10, 11, 12, 26, 28]))
 else (bif Nat.ble i 2633 then .alpha [1, 5] [3, 10, 11, 12, 27, 28]
 else (bif Nat.ble i 2634 then .alpha [1, 5] [3, 10, 11, 25, 26, 28]
 else .alpha [1, 5] [3, 10, 11, 26, 27, 28]))))
 else (bif Nat.ble i 2641 then (bif Nat.ble i 2638 then (bif Nat.ble i 2636 then .alpha [1, 5] [3, 11, 12, 26, 27, 28]
 else (bif Nat.ble i 2637 then .alpha [1, 5] [4, 9, 11, 12, 26, 28]
 else .alpha [1, 5] [4, 9, 11, 12, 27, 28]))
 else (bif Nat.ble i 2639 then .alpha [1, 5] [4, 10, 11, 12, 25, 28]
 else (bif Nat.ble i 2640 then .alpha [1, 5] [4, 10, 11, 12, 26, 28]
 else .alpha [1, 5] [4, 10, 11, 12, 27, 28])))
 else (bif Nat.ble i 2644 then (bif Nat.ble i 2642 then .alpha [1, 5] [4, 10, 11, 25, 27, 28]
 else (bif Nat.ble i 2643 then .alpha [1, 5] [4, 10, 12, 25, 27, 28]
 else .alpha [1, 5] [4, 10, 12, 26, 27, 28]))
 else (bif Nat.ble i 2645 then .alpha [1, 5] [4, 11, 12, 25, 27, 28]
 else (bif Nat.ble i 2646 then .alpha [1, 5] [4, 11, 12, 26, 27, 28]
 else .alpha [1, 5] [10, 11, 12, 25, 27, 28])))))
 else (bif Nat.ble i 2659 then (bif Nat.ble i 2653 then (bif Nat.ble i 2650 then (bif Nat.ble i 2648 then .alpha [1, 5] [10, 11, 12, 26, 27, 28]
 else (bif Nat.ble i 2649 then .alpha [1, 5] [10, 12, 25, 26, 27, 28]
 else .alpha [1, 5] [11, 12, 25, 26, 27, 28]))
 else (bif Nat.ble i 2651 then .alpha [2, 3] [0, 1, 13, 14, 17, 18]
 else (bif Nat.ble i 2652 then .alpha [2, 3] [0, 2, 13, 14, 17, 18]
 else .alpha [2, 3] [0, 2, 13, 14, 17, 19])))
 else (bif Nat.ble i 2656 then (bif Nat.ble i 2654 then .alpha [2, 3] [0, 2, 13, 15, 17, 18]
 else (bif Nat.ble i 2655 then .alpha [2, 3] [0, 2, 13, 15, 17, 19]
 else .alpha [2, 3] [0, 2, 13, 15, 18, 19]))
 else (bif Nat.ble i 2657 then .alpha [2, 3] [0, 2, 14, 15, 18, 19]
 else (bif Nat.ble i 2658 then .alpha [2, 3] [0, 3, 13, 14, 17, 19]
 else .alpha [2, 3] [0, 3, 13, 15, 17, 18]))))
 else (bif Nat.ble i 2665 then (bif Nat.ble i 2662 then (bif Nat.ble i 2660 then .alpha [2, 3] [0, 3, 13, 15, 17, 19]
 else (bif Nat.ble i 2661 then .alpha [2, 3] [0, 3, 13, 15, 18, 19]
 else .alpha [2, 3] [0, 3, 14, 15, 17, 18]))
 else (bif Nat.ble i 2663 then .alpha [2, 3] [0, 3, 14, 15, 17, 19]
 else (bif Nat.ble i 2664 then .alpha [2, 3] [0, 3, 14, 15, 18, 19]
 else .alpha [2, 3] [0, 4, 13, 15, 17, 18])))
 else (bif Nat.ble i 2668 then (bif Nat.ble i 2666 then .alpha [2, 3] [0, 4, 13, 15, 18, 19]
 else (bif Nat.ble i 2667 then .alpha [2, 3] [0, 4, 14, 15, 17, 18]
 else .alpha [2, 3] [0, 4, 14, 15, 17, 19]))
 else (bif Nat.ble i 2669 then .alpha [2, 3] [0, 4, 14, 15, 18, 19]
 else (bif Nat.ble i 2670 then .alpha [2, 3] [0, 13, 14, 15, 17, 18]
 else .alpha [2, 3] [0, 13, 14, 15, 17, 19]))))))

private def why624 (i : Nat) : Reason :=
 (bif Nat.ble i 2695 then (bif Nat.ble i 2683 then (bif Nat.ble i 2677 then (bif Nat.ble i 2674 then (bif Nat.ble i 2672 then .alpha [2, 3] [0, 13, 14, 15, 18, 19]
 else (bif Nat.ble i 2673 then .alpha [2, 3] [0, 13, 14, 17, 18, 19]
 else .alpha [2, 3] [0, 13, 15, 17, 18, 19]))
 else (bif Nat.ble i 2675 then .alpha [2, 3] [0, 14, 15, 17, 18, 19]
 else (bif Nat.ble i 2676 then .alpha [2, 3] [1, 2, 13, 16, 17, 19]
 else .alpha [2, 3] [1, 2, 13, 16, 17, 20])))
 else (bif Nat.ble i 2680 then (bif Nat.ble i 2678 then .alpha [2, 3] [1, 2, 13, 16, 19, 20]
 else (bif Nat.ble i 2679 then .alpha [2, 3] [1, 3, 13, 16, 17, 18]
 else .alpha [2, 3] [1, 3, 13, 16, 17, 19]))
 else (bif Nat.ble i 2681 then .alpha [2, 3] [1, 3, 13, 16, 17, 20]
 else (bif Nat.ble i 2682 then .alpha [2, 3] [1, 3, 13, 16, 18, 19]
 else .alpha [2, 3] [1, 3, 13, 16, 18, 20]))))
 else (bif Nat.ble i 2689 then (bif Nat.ble i 2686 then (bif Nat.ble i 2684 then .alpha [2, 3] [1, 3, 13, 16, 19, 20]
 else (bif Nat.ble i 2685 then .alpha [2, 3] [1, 3, 14, 16, 17, 18]
 else .alpha [2, 3] [1, 3, 14, 16, 17, 19]))
 else (bif Nat.ble i 2687 then .alpha [2, 3] [1, 3, 14, 16, 17, 20]
 else (bif Nat.ble i 2688 then .alpha [2, 3] [1, 3, 14, 16, 18, 19]
 else .alpha [2, 3] [1, 3, 14, 16, 18, 20])))
 else (bif Nat.ble i 2692 then (bif Nat.ble i 2690 then .alpha [2, 3] [1, 3, 14, 16, 19, 20]
 else (bif Nat.ble i 2691 then .alpha [2, 3] [1, 4, 13, 14, 17, 18]
 else .alpha [2, 3] [1, 4, 13, 14, 17, 20]))
 else (bif Nat.ble i 2693 then .alpha [2, 3] [1, 4, 13, 16, 17, 18]
 else (bif Nat.ble i 2694 then .alpha [2, 3] [1, 4, 13, 16, 17, 20]
 else .alpha [2, 3] [1, 4, 13, 16, 18, 20])))))
 else (bif Nat.ble i 2707 then (bif Nat.ble i 2701 then (bif Nat.ble i 2698 then (bif Nat.ble i 2696 then .alpha [2, 3] [1, 4, 14, 16, 17, 18]
 else (bif Nat.ble i 2697 then .alpha [2, 3] [1, 4, 14, 16, 17, 20]
 else .alpha [2, 3] [1, 4, 14, 16, 18, 20]))
 else (bif Nat.ble i 2699 then .alpha [2, 3] [1, 13, 14, 16, 17, 18]
 else (bif Nat.ble i 2700 then .alpha [2, 3] [1, 13, 14, 16, 17, 19]
 else .alpha [2, 3] [1, 13, 14, 16, 17, 20])))
 else (bif Nat.ble i 2704 then (bif Nat.ble i 2702 then .alpha [2, 3] [1, 13, 14, 16, 18, 19]
 else (bif Nat.ble i 2703 then .alpha [2, 3] [1, 13, 14, 16, 18, 20]
 else .alpha [2, 3] [1, 13, 14, 16, 19, 20]))
 else (bif Nat.ble i 2705 then .alpha [2, 3] [1, 13, 14, 17, 18, 19]
 else (bif Nat.ble i 2706 then .alpha [2, 3] [1, 13, 14, 17, 19, 20]
 else .alpha [2, 3] [1, 13, 16, 17, 18, 19]))))
 else (bif Nat.ble i 2713 then (bif Nat.ble i 2710 then (bif Nat.ble i 2708 then .alpha [2, 3] [1, 13, 16, 17, 19, 20]
 else (bif Nat.ble i 2709 then .alpha [2, 3] [1, 14, 16, 17, 18, 19]
 else .alpha [2, 3] [1, 14, 16, 17, 18, 20]))
 else (bif Nat.ble i 2711 then .alpha [2, 3] [1, 14, 16, 17, 19, 20]
 else (bif Nat.ble i 2712 then .alpha [2, 3] [2, 3, 13, 15, 17, 20]
 else .alpha [2, 3] [2, 3, 13, 15, 19, 20])))
 else (bif Nat.ble i 2716 then (bif Nat.ble i 2714 then .alpha [2, 3] [2, 3, 13, 16, 17, 19]
 else (bif Nat.ble i 2715 then .alpha [2, 3] [2, 3, 13, 16, 17, 20]
 else .alpha [2, 3] [2, 3, 13, 16, 18, 20]))
 else (bif Nat.ble i 2717 then .alpha [2, 3] [2, 3, 15, 16, 17, 20]
 else (bif Nat.ble i 2718 then .alpha [2, 3] [2, 3, 15, 16, 18, 19]
 else .alpha [2, 3] [2, 3, 15, 16, 19, 20]))))))

private def why672 (i : Nat) : Reason :=
 (bif Nat.ble i 2743 then (bif Nat.ble i 2731 then (bif Nat.ble i 2725 then (bif Nat.ble i 2722 then (bif Nat.ble i 2720 then .alpha [2, 3] [2, 4, 13, 14, 17, 19]
 else (bif Nat.ble i 2721 then .alpha [2, 3] [2, 4, 13, 15, 17, 19]
 else .alpha [2, 3] [2, 4, 13, 15, 17, 20]))
 else (bif Nat.ble i 2723 then .alpha [2, 3] [2, 4, 13, 15, 18, 20]
 else (bif Nat.ble i 2724 then .alpha [2, 3] [2, 4, 13, 15, 19, 20]
 else .alpha [2, 3] [2, 4, 13, 16, 17, 18])))
 else (bif Nat.ble i 2728 then (bif Nat.ble i 2726 then .alpha [2, 3] [2, 4, 13, 16, 17, 19]
 else (bif Nat.ble i 2727 then .alpha [2, 3] [2, 4, 13, 16, 17, 20]
 else .alpha [2, 3] [2, 4, 13, 16, 18, 19]))
 else (bif Nat.ble i 2729 then .alpha [2, 3] [2, 4, 13, 16, 18, 20]
 else (bif Nat.ble i 2730 then .alpha [2, 3] [2, 4, 13, 16, 19, 20]
 else .alpha [2, 3] [2, 4, 14, 16, 17, 19]))))
 else (bif Nat.ble i 2737 then (bif Nat.ble i 2734 then (bif Nat.ble i 2732 then .alpha [2, 3] [2, 4, 14, 16, 17, 20]
 else (bif Nat.ble i 2733 then .alpha [2, 3] [2, 4, 14, 16, 18, 19]
 else .alpha [2, 3] [2, 4, 14, 16, 18, 20]))
 else (bif Nat.ble i 2735 then .alpha [2, 3] [2, 4, 14, 16, 19, 20]
 else (bif Nat.ble i 2736 then .alpha [2, 3] [2, 4, 15, 16, 17, 18]
 else .alpha [2, 3] [2, 4, 15, 16, 17, 19])))
 else (bif Nat.ble i 2740 then (bif Nat.ble i 2738 then .alpha [2, 3] [2, 4, 15, 16, 17, 20]
 else (bif Nat.ble i 2739 then .alpha [2, 3] [2, 4, 15, 16, 18, 19]
 else .alpha [2, 3] [2, 4, 15, 16, 18, 20]))
 else (bif Nat.ble i 2741 then .alpha [2, 3] [2, 4, 15, 16, 19, 20]
 else (bif Nat.ble i 2742 then .alpha [2, 3] [2, 13, 14, 16, 17, 19]
 else .alpha [2, 3] [2, 13, 14, 16, 17, 20])))))
 else (bif Nat.ble i 2755 then (bif Nat.ble i 2749 then (bif Nat.ble i 2746 then (bif Nat.ble i 2744 then .alpha [2, 3] [2, 13, 14, 16, 18, 19]
 else (bif Nat.ble i 2745 then .alpha [2, 3] [2, 13, 14, 16, 18, 20]
 else .alpha [2, 3] [2, 13, 14, 16, 19, 20]))
 else (bif Nat.ble i 2747 then .alpha [2, 3] [2, 13, 14, 17, 18, 19]
 else (bif Nat.ble i 2748 then .alpha [2, 3] [2, 13, 14, 17, 19, 20]
 else .alpha [2, 3] [2, 13, 15, 16, 17, 19])))
 else (bif Nat.ble i 2752 then (bif Nat.ble i 2750 then .alpha [2, 3] [2, 13, 15, 16, 17, 20]
 else (bif Nat.ble i 2751 then .alpha [2, 3] [2, 13, 15, 16, 18, 20]
 else .alpha [2, 3] [2, 13, 15, 16, 19, 20]))
 else (bif Nat.ble i 2753 then .alpha [2, 3] [2, 13, 15, 17, 19, 20]
 else (bif Nat.ble i 2754 then .alpha [2, 3] [2, 13, 16, 17, 18, 19]
 else .alpha [2, 3] [2, 13, 16, 17, 18, 20]))))
 else (bif Nat.ble i 2761 then (bif Nat.ble i 2758 then (bif Nat.ble i 2756 then .alpha [2, 3] [2, 13, 16, 17, 19, 20]
 else (bif Nat.ble i 2757 then .alpha [2, 3] [2, 13, 16, 18, 19, 20]
 else .alpha [2, 3] [2, 14, 16, 17, 18, 19]))
 else (bif Nat.ble i 2759 then .alpha [2, 3] [2, 14, 16, 17, 19, 20]
 else (bif Nat.ble i 2760 then .alpha [2, 3] [2, 14, 16, 18, 19, 20]
 else .alpha [2, 3] [2, 15, 16, 17, 19, 20])))
 else (bif Nat.ble i 2764 then (bif Nat.ble i 2762 then .alpha [2, 3] [2, 15, 16, 18, 19, 20]
 else (bif Nat.ble i 2763 then .alpha [2, 3] [3, 4, 14, 15, 18, 20]
 else .alpha [2, 3] [3, 4, 14, 15, 19, 20]))
 else (bif Nat.ble i 2765 then .alpha [2, 3] [3, 4, 14, 16, 18, 19]
 else (bif Nat.ble i 2766 then .alpha [2, 3] [3, 4, 14, 16, 18, 20]
 else .alpha [2, 3] [3, 4, 14, 16, 19, 20]))))))

private def why720 (i : Nat) : Reason :=
 (bif Nat.ble i 2791 then (bif Nat.ble i 2779 then (bif Nat.ble i 2773 then (bif Nat.ble i 2770 then (bif Nat.ble i 2768 then .alpha [2, 3] [3, 4, 15, 16, 17, 19]
 else (bif Nat.ble i 2769 then .alpha [2, 3] [3, 4, 15, 16, 18, 19]
 else .alpha [2, 3] [3, 4, 15, 16, 18, 20]))
 else (bif Nat.ble i 2771 then .alpha [2, 3] [3, 4, 15, 16, 19, 20]
 else (bif Nat.ble i 2772 then .alpha [2, 3] [3, 13, 15, 16, 17, 19]
 else .alpha [2, 3] [3, 13, 15, 16, 17, 20])))
 else (bif Nat.ble i 2776 then (bif Nat.ble i 2774 then .alpha [2, 3] [3, 13, 15, 16, 18, 19]
 else (bif Nat.ble i 2775 then .alpha [2, 3] [3, 13, 15, 16, 18, 20]
 else .alpha [2, 3] [3, 13, 15, 16, 19, 20]))
 else (bif Nat.ble i 2777 then .alpha [2, 3] [3, 13, 15, 17, 18, 20]
 else (bif Nat.ble i 2778 then .alpha [2, 3] [3, 13, 15, 18, 19, 20]
 else .alpha [2, 3] [3, 13, 16, 18, 19, 20]))))
 else (bif Nat.ble i 2785 then (bif Nat.ble i 2782 then (bif Nat.ble i 2780 then .alpha [2, 3] [3, 14, 15, 16, 17, 20]
 else (bif Nat.ble i 2781 then .alpha [2, 3] [3, 14, 15, 16, 18, 19]
 else .alpha [2, 3] [3, 14, 15, 16, 18, 20]))
 else (bif Nat.ble i 2783 then .alpha [2, 3] [3, 14, 15, 16, 19, 20]
 else (bif Nat.ble i 2784 then .alpha [2, 3] [3, 14, 15, 17, 18, 20]
 else .alpha [2, 3] [3, 14, 15, 18, 19, 20])))
 else (bif Nat.ble i 2788 then (bif Nat.ble i 2786 then .alpha [2, 3] [3, 14, 16, 17, 18, 19]
 else (bif Nat.ble i 2787 then .alpha [2, 3] [3, 14, 16, 17, 18, 20]
 else .alpha [2, 3] [3, 14, 16, 17, 19, 20]))
 else (bif Nat.ble i 2789 then .alpha [2, 3] [3, 14, 16, 18, 19, 20]
 else (bif Nat.ble i 2790 then .alpha [2, 3] [3, 15, 16, 17, 18, 20]
 else .alpha [2, 3] [3, 15, 16, 17, 19, 20])))))
 else (bif Nat.ble i 2803 then (bif Nat.ble i 2797 then (bif Nat.ble i 2794 then (bif Nat.ble i 2792 then .alpha [2, 3] [3, 15, 16, 18, 19, 20]
 else (bif Nat.ble i 2793 then .alpha [2, 3] [4, 13, 15, 16, 17, 20]
 else .alpha [2, 3] [4, 13, 15, 16, 18, 19]))
 else (bif Nat.ble i 2795 then .alpha [2, 3] [4, 13, 15, 16, 18, 20]
 else (bif Nat.ble i 2796 then .alpha [2, 3] [4, 13, 15, 16, 19, 20]
 else .alpha [2, 3] [4, 13, 15, 17, 18, 20])))
 else (bif Nat.ble i 2800 then (bif Nat.ble i 2798 then .alpha [2, 3] [4, 13, 16, 18, 19, 20]
 else (bif Nat.ble i 2799 then .alpha [2, 3] [4, 14, 15, 16, 17, 20]
 else .alpha [2, 3] [4, 14, 15, 16, 18, 19]))
 else (bif Nat.ble i 2801 then .alpha [2, 3] [4, 14, 15, 16, 18, 20]
 else (bif Nat.ble i 2802 then .alpha [2, 3] [4, 14, 15, 16, 19, 20]
 else .alpha [2, 3] [4, 14, 15, 17, 18, 20]))))
 else (bif Nat.ble i 2809 then (bif Nat.ble i 2806 then (bif Nat.ble i 2804 then .alpha [2, 3] [4, 14, 15, 17, 19, 20]
 else (bif Nat.ble i 2805 then .alpha [2, 3] [4, 14, 15, 18, 19, 20]
 else .alpha [2, 3] [4, 14, 16, 17, 18, 20]))
 else (bif Nat.ble i 2807 then .alpha [2, 3] [4, 14, 16, 17, 19, 20]
 else (bif Nat.ble i 2808 then .alpha [2, 3] [4, 14, 16, 18, 19, 20]
 else .alpha [2, 3] [4, 15, 16, 17, 18, 20])))
 else (bif Nat.ble i 2812 then (bif Nat.ble i 2810 then .alpha [2, 3] [4, 15, 16, 17, 19, 20]
 else (bif Nat.ble i 2811 then .alpha [2, 3] [4, 15, 16, 18, 19, 20]
 else .alpha [2, 3] [13, 14, 15, 16, 17, 20]))
 else (bif Nat.ble i 2813 then .alpha [2, 3] [13, 14, 15, 17, 18, 20]
 else (bif Nat.ble i 2814 then .alpha [2, 3] [13, 14, 16, 17, 19, 20]
 else .alpha [2, 3] [13, 15, 16, 17, 19, 20]))))))

private def why768 (i : Nat) : Reason :=
 (bif Nat.ble i 2839 then (bif Nat.ble i 2827 then (bif Nat.ble i 2821 then (bif Nat.ble i 2818 then (bif Nat.ble i 2816 then .alpha [2, 3] [13, 15, 16, 18, 19, 20]
 else (bif Nat.ble i 2817 then .alpha [2, 3] [13, 15, 17, 18, 19, 20]
 else .alpha [2, 3] [13, 16, 17, 18, 19, 20]))
 else (bif Nat.ble i 2819 then .alpha [2, 3] [14, 15, 16, 18, 19, 20]
 else (bif Nat.ble i 2820 then .alpha [2, 3] [14, 15, 17, 18, 19, 20]
 else .alpha [2, 3] [14, 16, 17, 18, 19, 20])))
 else (bif Nat.ble i 2824 then (bif Nat.ble i 2822 then .alpha [2, 4] [0, 1, 13, 14, 21, 22]
 else (bif Nat.ble i 2823 then .alpha [2, 4] [0, 2, 13, 14, 21, 22]
 else .alpha [2, 4] [0, 2, 13, 15, 21, 22]))
 else (bif Nat.ble i 2825 then .alpha [2, 4] [0, 2, 13, 15, 21, 23]
 else (bif Nat.ble i 2826 then .alpha [2, 4] [0, 2, 13, 15, 22, 23]
 else .alpha [2, 4] [0, 2, 14, 15, 21, 22]))))
 else (bif Nat.ble i 2833 then (bif Nat.ble i 2830 then (bif Nat.ble i 2828 then .alpha [2, 4] [0, 3, 13, 14, 21, 22]
 else (bif Nat.ble i 2829 then .alpha [2, 4] [0, 3, 13, 15, 21, 22]
 else .alpha [2, 4] [0, 3, 14, 15, 21, 22]))
 else (bif Nat.ble i 2831 then .alpha [2, 4] [0, 3, 14, 15, 21, 23]
 else (bif Nat.ble i 2832 then .alpha [2, 4] [0, 3, 14, 15, 22, 23]
 else .alpha [2, 4] [0, 4, 13, 15, 21, 22])))
 else (bif Nat.ble i 2836 then (bif Nat.ble i 2834 then .alpha [2, 4] [0, 4, 14, 15, 21, 22]
 else (bif Nat.ble i 2835 then .alpha [2, 4] [0, 13, 14, 15, 21, 22]
 else .alpha [2, 4] [0, 13, 14, 15, 21, 23]))
 else (bif Nat.ble i 2837 then .alpha [2, 4] [0, 13, 14, 15, 22, 23]
 else (bif Nat.ble i 2838 then .alpha [2, 4] [0, 14, 15, 21, 22, 23]
 else .alpha [2, 4] [1, 2, 13, 16, 21, 22])))))
 else (bif Nat.ble i 2851 then (bif Nat.ble i 2845 then (bif Nat.ble i 2842 then (bif Nat.ble i 2840 then .alpha [2, 4] [1, 2, 13, 16, 21, 23]
 else (bif Nat.ble i 2841 then .alpha [2, 4] [1, 2, 13, 16, 21, 24]
 else .alpha [2, 4] [1, 2, 13, 16, 22, 23]))
 else (bif Nat.ble i 2843 then .alpha [2, 4] [1, 2, 13, 16, 23, 24]
 else (bif Nat.ble i 2844 then .alpha [2, 4] [1, 3, 13, 16, 21, 23]
 else .alpha [2, 4] [1, 3, 13, 16, 21, 24])))
 else (bif Nat.ble i 2848 then (bif Nat.ble i 2846 then .alpha [2, 4] [1, 3, 13, 16, 22, 23]
 else (bif Nat.ble i 2847 then .alpha [2, 4] [1, 3, 13, 16, 23, 24]
 else .alpha [2, 4] [1, 3, 14, 16, 21, 23]))
 else (bif Nat.ble i 2849 then .alpha [2, 4] [1, 3, 14, 16, 21, 24]
 else (bif Nat.ble i 2850 then .alpha [2, 4] [1, 3, 14, 16, 22, 23]
 else .alpha [2, 4] [1, 3, 14, 16, 22, 24]))))
 else (bif Nat.ble i 2857 then (bif Nat.ble i 2854 then (bif Nat.ble i 2852 then .alpha [2, 4] [1, 3, 14, 16, 23, 24]
 else (bif Nat.ble i 2853 then .alpha [2, 4] [1, 4, 13, 14, 21, 23]
 else .alpha [2, 4] [1, 4, 13, 14, 22, 23]))
 else (bif Nat.ble i 2855 then .alpha [2, 4] [1, 4, 13, 14, 23, 24]
 else (bif Nat.ble i 2856 then .alpha [2, 4] [1, 4, 13, 16, 21, 23]
 else .alpha [2, 4] [1, 4, 13, 16, 22, 23])))
 else (bif Nat.ble i 2860 then (bif Nat.ble i 2858 then .alpha [2, 4] [1, 4, 13, 16, 23, 24]
 else (bif Nat.ble i 2859 then .alpha [2, 4] [1, 4, 14, 16, 21, 23]
 else .alpha [2, 4] [1, 4, 14, 16, 21, 24]))
 else (bif Nat.ble i 2861 then .alpha [2, 4] [1, 4, 14, 16, 22, 23]
 else (bif Nat.ble i 2862 then .alpha [2, 4] [1, 4, 14, 16, 23, 24]
 else .alpha [2, 4] [1, 13, 14, 16, 21, 22]))))))

private def why816 (i : Nat) : Reason :=
 (bif Nat.ble i 2887 then (bif Nat.ble i 2875 then (bif Nat.ble i 2869 then (bif Nat.ble i 2866 then (bif Nat.ble i 2864 then .alpha [2, 4] [1, 13, 14, 16, 21, 23]
 else (bif Nat.ble i 2865 then .alpha [2, 4] [1, 13, 14, 16, 21, 24]
 else .alpha [2, 4] [1, 13, 14, 16, 22, 23]))
 else (bif Nat.ble i 2867 then .alpha [2, 4] [1, 13, 14, 16, 23, 24]
 else (bif Nat.ble i 2868 then .alpha [2, 4] [1, 13, 14, 21, 22, 23]
 else .alpha [2, 4] [1, 13, 14, 21, 23, 24])))
 else (bif Nat.ble i 2872 then (bif Nat.ble i 2870 then .alpha [2, 4] [1, 13, 16, 21, 22, 23]
 else (bif Nat.ble i 2871 then .alpha [2, 4] [1, 13, 16, 21, 23, 24]
 else .alpha [2, 4] [1, 14, 16, 21, 22, 23]))
 else (bif Nat.ble i 2873 then .alpha [2, 4] [1, 14, 16, 21, 23, 24]
 else (bif Nat.ble i 2874 then .alpha [2, 4] [2, 4, 13, 15, 21, 24]
 else .alpha [2, 4] [2, 4, 13, 15, 22, 23]))))
 else (bif Nat.ble i 2881 then (bif Nat.ble i 2878 then (bif Nat.ble i 2876 then .alpha [2, 4] [2, 4, 13, 15, 22, 24]
 else (bif Nat.ble i 2877 then .alpha [2, 4] [2, 4, 13, 15, 23, 24]
 else .alpha [2, 4] [2, 4, 13, 16, 21, 23]))
 else (bif Nat.ble i 2879 then .alpha [2, 4] [2, 4, 13, 16, 21, 24]
 else (bif Nat.ble i 2880 then .alpha [2, 4] [2, 4, 13, 16, 22, 23]
 else .alpha [2, 4] [2, 4, 13, 16, 22, 24])))
 else (bif Nat.ble i 2884 then (bif Nat.ble i 2882 then .alpha [2, 4] [2, 4, 13, 16, 23, 24]
 else (bif Nat.ble i 2883 then .alpha [2, 4] [2, 4, 14, 15, 22, 23]
 else .alpha [2, 4] [2, 4, 14, 16, 21, 23]))
 else (bif Nat.ble i 2885 then .alpha [2, 4] [2, 4, 14, 16, 21, 24]
 else (bif Nat.ble i 2886 then .alpha [2, 4] [2, 4, 14, 16, 22, 23]
 else .alpha [2, 4] [2, 4, 14, 16, 22, 24])))))
 else (bif Nat.ble i 2899 then (bif Nat.ble i 2893 then (bif Nat.ble i 2890 then (bif Nat.ble i 2888 then .alpha [2, 4] [2, 4, 14, 16, 23, 24]
 else (bif Nat.ble i 2889 then .alpha [2, 4] [2, 4, 15, 16, 21, 23]
 else .alpha [2, 4] [2, 4, 15, 16, 21, 24]))
 else (bif Nat.ble i 2891 then .alpha [2, 4] [2, 4, 15, 16, 22, 23]
 else (bif Nat.ble i 2892 then .alpha [2, 4] [2, 4, 15, 16, 22, 24]
 else .alpha [2, 4] [2, 4, 15, 16, 23, 24])))
 else (bif Nat.ble i 2896 then (bif Nat.ble i 2894 then .alpha [2, 4] [2, 13, 14, 16, 21, 23]
 else (bif Nat.ble i 2895 then .alpha [2, 4] [2, 13, 14, 16, 21, 24]
 else .alpha [2, 4] [2, 13, 14, 16, 22, 23]))
 else (bif Nat.ble i 2897 then .alpha [2, 4] [2, 13, 14, 16, 22, 24]
 else (bif Nat.ble i 2898 then .alpha [2, 4] [2, 13, 14, 16, 23, 24]
 else .alpha [2, 4] [2, 13, 14, 21, 23, 24]))))
 else (bif Nat.ble i 2905 then (bif Nat.ble i 2902 then (bif Nat.ble i 2900 then .alpha [2, 4] [2, 13, 14, 22, 23, 24]
 else (bif Nat.ble i 2901 then .alpha [2, 4] [2, 13, 15, 16, 21, 23]
 else .alpha [2, 4] [2, 13, 15, 16, 21, 24]))
 else (bif Nat.ble i 2903 then .alpha [2, 4] [2, 13, 15, 16, 22, 23]
 else (bif Nat.ble i 2904 then .alpha [2, 4] [2, 13, 15, 16, 22, 24]
 else .alpha [2, 4] [2, 13, 15, 21, 23, 24])))
 else (bif Nat.ble i 2908 then (bif Nat.ble i 2906 then .alpha [2, 4] [2, 13, 16, 21, 23, 24]
 else (bif Nat.ble i 2907 then .alpha [2, 4] [2, 13, 16, 22, 23, 24]
 else .alpha [2, 4] [2, 14, 16, 21, 22, 23]))
 else (bif Nat.ble i 2909 then .alpha [2, 4] [2, 14, 16, 21, 23, 24]
 else (bif Nat.ble i 2910 then .alpha [2, 4] [2, 14, 16, 22, 23, 24]
 else .alpha [2, 4] [2, 15, 16, 21, 22, 23]))))))

private def why864 (i : Nat) : Reason :=
 (bif Nat.ble i 2935 then (bif Nat.ble i 2923 then (bif Nat.ble i 2917 then (bif Nat.ble i 2914 then (bif Nat.ble i 2912 then .alpha [2, 4] [2, 15, 16, 21, 23, 24]
 else (bif Nat.ble i 2913 then .alpha [2, 4] [3, 4, 14, 15, 22, 23]
 else .alpha [2, 4] [3, 4, 14, 15, 22, 24]))
 else (bif Nat.ble i 2915 then .alpha [2, 4] [3, 4, 14, 15, 23, 24]
 else (bif Nat.ble i 2916 then .alpha [2, 4] [3, 4, 14, 16, 21, 23]
 else .alpha [2, 4] [3, 4, 14, 16, 22, 23])))
 else (bif Nat.ble i 2920 then (bif Nat.ble i 2918 then .alpha [2, 4] [3, 4, 14, 16, 22, 24]
 else (bif Nat.ble i 2919 then .alpha [2, 4] [3, 4, 14, 16, 23, 24]
 else .alpha [2, 4] [3, 4, 15, 16, 21, 23]))
 else (bif Nat.ble i 2921 then .alpha [2, 4] [3, 4, 15, 16, 21, 24]
 else (bif Nat.ble i 2922 then .alpha [2, 4] [3, 4, 15, 16, 22, 23]
 else .alpha [2, 4] [3, 4, 15, 16, 22, 24]))))
 else (bif Nat.ble i 2929 then (bif Nat.ble i 2926 then (bif Nat.ble i 2924 then .alpha [2, 4] [3, 4, 15, 16, 23, 24]
 else (bif Nat.ble i 2925 then .alpha [2, 4] [3, 13, 15, 16, 21, 24]
 else .alpha [2, 4] [3, 13, 15, 16, 22, 23]))
 else (bif Nat.ble i 2927 then .alpha [2, 4] [3, 13, 15, 16, 22, 24]
 else (bif Nat.ble i 2928 then .alpha [2, 4] [3, 13, 15, 16, 23, 24]
 else .alpha [2, 4] [3, 13, 15, 21, 22, 24])))
 else (bif Nat.ble i 2932 then (bif Nat.ble i 2930 then .alpha [2, 4] [3, 13, 15, 22, 23, 24]
 else (bif Nat.ble i 2931 then .alpha [2, 4] [3, 14, 15, 16, 21, 23]
 else .alpha [2, 4] [3, 14, 15, 16, 21, 24]))
 else (bif Nat.ble i 2933 then .alpha [2, 4] [3, 14, 15, 16, 22, 23]
 else (bif Nat.ble i 2934 then .alpha [2, 4] [3, 14, 15, 16, 22, 24]
 else .alpha [2, 4] [3, 14, 15, 16, 23, 24])))))
 else (bif Nat.ble i 2947 then (bif Nat.ble i 2941 then (bif Nat.ble i 2938 then (bif Nat.ble i 2936 then .alpha [2, 4] [3, 14, 15, 21, 22, 23]
 else (bif Nat.ble i 2937 then .alpha [2, 4] [3, 14, 15, 21, 22, 24]
 else .alpha [2, 4] [3, 14, 15, 22, 23, 24]))
 else (bif Nat.ble i 2939 then .alpha [2, 4] [3, 14, 16, 21, 23, 24]
 else (bif Nat.ble i 2940 then .alpha [2, 4] [3, 14, 16, 22, 23, 24]
 else .alpha [2, 4] [3, 15, 16, 21, 22, 23])))
 else (bif Nat.ble i 2944 then (bif Nat.ble i 2942 then .alpha [2, 4] [3, 15, 16, 21, 22, 24]
 else (bif Nat.ble i 2943 then .alpha [2, 4] [3, 15, 16, 22, 23, 24]
 else .alpha [2, 4] [4, 13, 15, 16, 22, 24]))
 else (bif Nat.ble i 2945 then .alpha [2, 4] [4, 13, 15, 16, 23, 24]
 else (bif Nat.ble i 2946 then .alpha [2, 4] [4, 13, 16, 22, 23, 24]
 else .alpha [2, 4] [4, 14, 15, 16, 21, 24]))))
 else (bif Nat.ble i 2953 then (bif Nat.ble i 2950 then (bif Nat.ble i 2948 then .alpha [2, 4] [4, 14, 15, 16, 22, 23]
 else (bif Nat.ble i 2949 then .alpha [2, 4] [4, 14, 15, 16, 22, 24]
 else .alpha [2, 4] [4, 14, 15, 16, 23, 24]))
 else (bif Nat.ble i 2951 then .alpha [2, 4] [4, 14, 15, 21, 22, 24]
 else (bif Nat.ble i 2952 then .alpha [2, 4] [4, 15, 16, 21, 22, 23]
 else .alpha [2, 4] [4, 15, 16, 21, 22, 24])))
 else (bif Nat.ble i 2956 then (bif Nat.ble i 2954 then .alpha [2, 4] [4, 15, 16, 21, 23, 24]
 else (bif Nat.ble i 2955 then .alpha [2, 4] [4, 15, 16, 22, 23, 24]
 else .alpha [2, 4] [13, 14, 15, 16, 21, 24]))
 else (bif Nat.ble i 2957 then .alpha [2, 4] [14, 15, 16, 21, 22, 24]
 else (bif Nat.ble i 2958 then .alpha [2, 4] [15, 16, 21, 22, 23, 24]
 else .alpha [2, 5] [0, 1, 13, 14, 25, 26]))))))

private def why912 (i : Nat) : Reason :=
 (bif Nat.ble i 2983 then (bif Nat.ble i 2971 then (bif Nat.ble i 2965 then (bif Nat.ble i 2962 then (bif Nat.ble i 2960 then .alpha [2, 5] [0, 2, 13, 14, 25, 26]
 else (bif Nat.ble i 2961 then .alpha [2, 5] [0, 2, 13, 15, 25, 26]
 else .alpha [2, 5] [0, 2, 13, 15, 25, 27]))
 else (bif Nat.ble i 2963 then .alpha [2, 5] [0, 2, 13, 15, 26, 27]
 else (bif Nat.ble i 2964 then .alpha [2, 5] [0, 3, 13, 15, 25, 26]
 else .alpha [2, 5] [0, 3, 14, 15, 25, 26])))
 else (bif Nat.ble i 2968 then (bif Nat.ble i 2966 then .alpha [2, 5] [0, 4, 13, 15, 25, 26]
 else (bif Nat.ble i 2967 then .alpha [2, 5] [0, 4, 14, 15, 25, 26]
 else .alpha [2, 5] [0, 13, 14, 15, 25, 26]))
 else (bif Nat.ble i 2969 then .alpha [2, 5] [0, 14, 15, 25, 26, 27]
 else (bif Nat.ble i 2970 then .alpha [2, 5] [1, 2, 13, 16, 25, 27]
 else .alpha [2, 5] [1, 2, 13, 16, 26, 27]))))
 else (bif Nat.ble i 2977 then (bif Nat.ble i 2974 then (bif Nat.ble i 2972 then .alpha [2, 5] [1, 2, 13, 16, 27, 28]
 else (bif Nat.ble i 2973 then .alpha [2, 5] [1, 3, 13, 16, 25, 26]
 else .alpha [2, 5] [1, 3, 13, 16, 25, 27]))
 else (bif Nat.ble i 2975 then .alpha [2, 5] [1, 3, 13, 16, 25, 28]
 else (bif Nat.ble i 2976 then .alpha [2, 5] [1, 3, 13, 16, 26, 27]
 else .alpha [2, 5] [1, 3, 14, 16, 25, 26])))
 else (bif Nat.ble i 2980 then (bif Nat.ble i 2978 then .alpha [2, 5] [1, 3, 14, 16, 25, 27]
 else (bif Nat.ble i 2979 then .alpha [2, 5] [1, 3, 14, 16, 25, 28]
 else .alpha [2, 5] [1, 3, 14, 16, 26, 27]))
 else (bif Nat.ble i 2981 then .alpha [2, 5] [1, 3, 14, 16, 27, 28]
 else (bif Nat.ble i 2982 then .alpha [2, 5] [1, 4, 13, 16, 25, 26]
 else .alpha [2, 5] [1, 4, 13, 16, 25, 27])))))
 else (bif Nat.ble i 2995 then (bif Nat.ble i 2989 then (bif Nat.ble i 2986 then (bif Nat.ble i 2984 then .alpha [2, 5] [1, 4, 13, 16, 25, 28]
 else (bif Nat.ble i 2985 then .alpha [2, 5] [1, 4, 13, 16, 26, 27]
 else .alpha [2, 5] [1, 4, 14, 16, 25, 26]))
 else (bif Nat.ble i 2987 then .alpha [2, 5] [1, 4, 14, 16, 25, 27]
 else (bif Nat.ble i 2988 then .alpha [2, 5] [1, 4, 14, 16, 26, 27]
 else .alpha [2, 5] [1, 13, 14, 16, 25, 27])))
 else (bif Nat.ble i 2992 then (bif Nat.ble i 2990 then .alpha [2, 5] [1, 13, 14, 16, 26, 27]
 else (bif Nat.ble i 2991 then .alpha [2, 5] [1, 13, 14, 25, 26, 27]
 else .alpha [2, 5] [1, 14, 16, 25, 26, 27]))
 else (bif Nat.ble i 2993 then .alpha [2, 5] [2, 3, 13, 15, 25, 28]
 else (bif Nat.ble i 2994 then .alpha [2, 5] [2, 3, 13, 15, 26, 28]
 else .alpha [2, 5] [2, 3, 13, 16, 25, 28]))))
 else (bif Nat.ble i 3001 then (bif Nat.ble i 2998 then (bif Nat.ble i 2996 then .alpha [2, 5] [2, 3, 13, 16, 26, 28]
 else (bif Nat.ble i 2997 then .alpha [2, 5] [2, 3, 15, 16, 25, 28]
 else .alpha [2, 5] [2, 3, 15, 16, 26, 28]))
 else (bif Nat.ble i 2999 then .alpha [2, 5] [2, 4, 13, 15, 25, 28]
 else (bif Nat.ble i 3000 then .alpha [2, 5] [2, 4, 13, 15, 26, 28]
 else .alpha [2, 5] [2, 4, 13, 15, 27, 28])))
 else (bif Nat.ble i 3004 then (bif Nat.ble i 3002 then .alpha [2, 5] [2, 4, 13, 16, 25, 27]
 else (bif Nat.ble i 3003 then .alpha [2, 5] [2, 4, 13, 16, 25, 28]
 else .alpha [2, 5] [2, 4, 13, 16, 26, 27]))
 else (bif Nat.ble i 3005 then .alpha [2, 5] [2, 4, 13, 16, 27, 28]
 else (bif Nat.ble i 3006 then .alpha [2, 5] [2, 4, 14, 16, 25, 28]
 else .alpha [2, 5] [2, 4, 14, 16, 26, 27]))))))

private def why960 (i : Nat) : Reason :=
 (bif Nat.ble i 3031 then (bif Nat.ble i 3019 then (bif Nat.ble i 3013 then (bif Nat.ble i 3010 then (bif Nat.ble i 3008 then .alpha [2, 5] [2, 4, 14, 16, 26, 28]
 else (bif Nat.ble i 3009 then .alpha [2, 5] [2, 4, 14, 16, 27, 28]
 else .alpha [2, 5] [2, 4, 15, 16, 25, 27]))
 else (bif Nat.ble i 3011 then .alpha [2, 5] [2, 4, 15, 16, 25, 28]
 else (bif Nat.ble i 3012 then .alpha [2, 5] [2, 4, 15, 16, 26, 27]
 else .alpha [2, 5] [2, 4, 15, 16, 26, 28])))
 else (bif Nat.ble i 3016 then (bif Nat.ble i 3014 then .alpha [2, 5] [2, 4, 15, 16, 27, 28]
 else (bif Nat.ble i 3015 then .alpha [2, 5] [2, 13, 15, 16, 25, 27]
 else .alpha [2, 5] [2, 13, 15, 16, 25, 28]))
 else (bif Nat.ble i 3017 then .alpha [2, 5] [2, 13, 15, 16, 26, 27]
 else (bif Nat.ble i 3018 then .alpha [2, 5] [2, 13, 15, 16, 26, 28]
 else .alpha [2, 5] [2, 13, 15, 25, 26, 28]))))
 else (bif Nat.ble i 3025 then (bif Nat.ble i 3022 then (bif Nat.ble i 3020 then .alpha [2, 5] [2, 13, 16, 25, 27, 28]
 else (bif Nat.ble i 3021 then .alpha [2, 5] [3, 4, 14, 16, 26, 28]
 else .alpha [2, 5] [3, 4, 15, 16, 25, 27]))
 else (bif Nat.ble i 3023 then .alpha [2, 5] [3, 4, 15, 16, 25, 28]
 else (bif Nat.ble i 3024 then .alpha [2, 5] [3, 4, 15, 16, 26, 27]
 else .alpha [2, 5] [3, 4, 15, 16, 26, 28])))
 else (bif Nat.ble i 3028 then (bif Nat.ble i 3026 then .alpha [2, 5] [3, 4, 15, 16, 27, 28]
 else (bif Nat.ble i 3027 then .alpha [2, 5] [3, 13, 15, 16, 25, 28]
 else .alpha [2, 5] [3, 13, 15, 16, 26, 28]))
 else (bif Nat.ble i 3029 then .alpha [2, 5] [3, 13, 15, 16, 27, 28]
 else (bif Nat.ble i 3030 then .alpha [2, 5] [3, 13, 16, 25, 27, 28]
 else .alpha [2, 5] [3, 14, 15, 16, 25, 27])))))
 else (bif Nat.ble i 3043 then (bif Nat.ble i 3037 then (bif Nat.ble i 3034 then (bif Nat.ble i 3032 then .alpha [2, 5] [3, 14, 15, 16, 25, 28]
 else (bif Nat.ble i 3033 then .alpha [2, 5] [3, 14, 15, 16, 26, 27]
 else .alpha [2, 5] [3, 14, 15, 16, 26, 28]))
 else (bif Nat.ble i 3035 then .alpha [2, 5] [3, 14, 15, 16, 27, 28]
 else (bif Nat.ble i 3036 then .alpha [2, 5] [3, 14, 16, 26, 27, 28]
 else .alpha [2, 5] [3, 15, 16, 25, 27, 28])))
 else (bif Nat.ble i 3040 then (bif Nat.ble i 3038 then .alpha [2, 5] [3, 15, 16, 26, 27, 28]
 else (bif Nat.ble i 3039 then .alpha [2, 5] [4, 13, 15, 16, 26, 27]
 else .alpha [2, 5] [4, 13, 15, 16, 26, 28]))
 else (bif Nat.ble i 3041 then .alpha [2, 5] [4, 14, 15, 16, 25, 28]
 else (bif Nat.ble i 3042 then .alpha [2, 5] [4, 14, 15, 16, 26, 27]
 else .alpha [2, 5] [4, 14, 15, 16, 26, 28]))))
 else (bif Nat.ble i 3049 then (bif Nat.ble i 3046 then (bif Nat.ble i 3044 then .alpha [2, 5] [4, 14, 15, 16, 27, 28]
 else (bif Nat.ble i 3045 then .alpha [2, 5] [4, 14, 15, 25, 26, 28]
 else .alpha [2, 5] [4, 14, 16, 26, 27, 28]))
 else (bif Nat.ble i 3047 then .alpha [2, 5] [4, 15, 16, 25, 26, 27]
 else (bif Nat.ble i 3048 then .alpha [2, 5] [4, 15, 16, 25, 26, 28]
 else .alpha [2, 5] [4, 15, 16, 26, 27, 28])))
 else (bif Nat.ble i 3052 then (bif Nat.ble i 3050 then .alpha [2, 5] [13, 14, 15, 16, 26, 28]
 else (bif Nat.ble i 3051 then .alpha [3, 4] [0, 1, 17, 18, 21, 22]
 else .alpha [3, 4] [0, 2, 17, 18, 21, 22]))
 else (bif Nat.ble i 3053 then .alpha [3, 4] [0, 2, 17, 18, 21, 23]
 else (bif Nat.ble i 3054 then .alpha [3, 4] [0, 2, 17, 19, 21, 22]
 else .alpha [3, 4] [0, 2, 17, 19, 21, 23]))))))

private def why1008 (i : Nat) : Reason :=
 (bif Nat.ble i 3079 then (bif Nat.ble i 3067 then (bif Nat.ble i 3061 then (bif Nat.ble i 3058 then (bif Nat.ble i 3056 then .alpha [3, 4] [0, 2, 18, 19, 21, 22]
 else (bif Nat.ble i 3057 then .alpha [3, 4] [0, 2, 18, 19, 21, 23]
 else .alpha [3, 4] [0, 2, 18, 19, 22, 23]))
 else (bif Nat.ble i 3059 then .alpha [3, 4] [0, 3, 17, 18, 21, 22]
 else (bif Nat.ble i 3060 then .alpha [3, 4] [0, 3, 17, 19, 21, 22]
 else .alpha [3, 4] [0, 3, 17, 19, 21, 23])))
 else (bif Nat.ble i 3064 then (bif Nat.ble i 3062 then .alpha [3, 4] [0, 3, 17, 19, 22, 23]
 else (bif Nat.ble i 3063 then .alpha [3, 4] [0, 3, 18, 19, 21, 22]
 else .alpha [3, 4] [0, 3, 18, 19, 21, 23]))
 else (bif Nat.ble i 3065 then .alpha [3, 4] [0, 3, 18, 19, 22, 23]
 else (bif Nat.ble i 3066 then .alpha [3, 4] [0, 4, 17, 18, 21, 22]
 else .alpha [3, 4] [0, 4, 18, 19, 21, 22]))))
 else (bif Nat.ble i 3073 then (bif Nat.ble i 3070 then (bif Nat.ble i 3068 then .alpha [3, 4] [0, 4, 18, 19, 22, 23]
 else (bif Nat.ble i 3069 then .alpha [3, 4] [0, 17, 18, 19, 21, 22]
 else .alpha [3, 4] [0, 17, 18, 19, 21, 23]))
 else (bif Nat.ble i 3071 then .alpha [3, 4] [0, 17, 19, 21, 22, 23]
 else (bif Nat.ble i 3072 then .alpha [3, 4] [0, 18, 19, 21, 22, 23]
 else .alpha [3, 4] [1, 2, 17, 19, 21, 23])))
 else (bif Nat.ble i 3076 then (bif Nat.ble i 3074 then .alpha [3, 4] [1, 2, 17, 19, 21, 24]
 else (bif Nat.ble i 3075 then .alpha [3, 4] [1, 2, 17, 19, 23, 24]
 else .alpha [3, 4] [1, 2, 17, 20, 21, 23]))
 else (bif Nat.ble i 3077 then .alpha [3, 4] [1, 2, 17, 20, 21, 24]
 else (bif Nat.ble i 3078 then .alpha [3, 4] [1, 2, 17, 20, 22, 23]
 else .alpha [3, 4] [1, 2, 17, 20, 23, 24])))))
 else (bif Nat.ble i 3091 then (bif Nat.ble i 3085 then (bif Nat.ble i 3082 then (bif Nat.ble i 3080 then .alpha [3, 4] [1, 2, 19, 20, 21, 23]
 else (bif Nat.ble i 3081 then .alpha [3, 4] [1, 2, 19, 20, 23, 24]
 else .alpha [3, 4] [1, 3, 17, 18, 21, 24]))
 else (bif Nat.ble i 3083 then .alpha [3, 4] [1, 3, 17, 19, 21, 23]
 else (bif Nat.ble i 3084 then .alpha [3, 4] [1, 3, 17, 19, 21, 24]
 else .alpha [3, 4] [1, 3, 17, 19, 22, 23])))
 else (bif Nat.ble i 3088 then (bif Nat.ble i 3086 then .alpha [3, 4] [1, 3, 17, 19, 23, 24]
 else (bif Nat.ble i 3087 then .alpha [3, 4] [1, 3, 17, 20, 21, 23]
 else .alpha [3, 4] [1, 3, 17, 20, 21, 24]))
 else (bif Nat.ble i 3089 then .alpha [3, 4] [1, 3, 17, 20, 22, 23]
 else (bif Nat.ble i 3090 then .alpha [3, 4] [1, 3, 17, 20, 23, 24]
 else .alpha [3, 4] [1, 3, 18, 19, 21, 23]))))
 else (bif Nat.ble i 3097 then (bif Nat.ble i 3094 then (bif Nat.ble i 3092 then .alpha [3, 4] [1, 3, 18, 19, 21, 24]
 else (bif Nat.ble i 3093 then .alpha [3, 4] [1, 3, 18, 19, 22, 23]
 else .alpha [3, 4] [1, 3, 18, 19, 23, 24]))
 else (bif Nat.ble i 3095 then .alpha [3, 4] [1, 3, 18, 20, 21, 23]
 else (bif Nat.ble i 3096 then .alpha [3, 4] [1, 3, 18, 20, 22, 24]
 else .alpha [3, 4] [1, 3, 19, 20, 21, 23])))
 else (bif Nat.ble i 3100 then (bif Nat.ble i 3098 then .alpha [3, 4] [1, 3, 19, 20, 21, 24]
 else (bif Nat.ble i 3099 then .alpha [3, 4] [1, 3, 19, 20, 22, 23]
 else .alpha [3, 4] [1, 3, 19, 20, 23, 24]))
 else (bif Nat.ble i 3101 then .alpha [3, 4] [1, 4, 17, 18, 21, 22]
 else (bif Nat.ble i 3102 then .alpha [3, 4] [1, 4, 17, 18, 21, 24]
 else .alpha [3, 4] [1, 4, 17, 18, 22, 23]))))))

private def why1056 (i : Nat) : Reason :=
 (bif Nat.ble i 3127 then (bif Nat.ble i 3115 then (bif Nat.ble i 3109 then (bif Nat.ble i 3106 then (bif Nat.ble i 3104 then .alpha [3, 4] [1, 4, 17, 20, 21, 23]
 else (bif Nat.ble i 3105 then .alpha [3, 4] [1, 4, 17, 20, 22, 23]
 else .alpha [3, 4] [1, 4, 17, 20, 23, 24]))
 else (bif Nat.ble i 3107 then .alpha [3, 4] [1, 4, 18, 20, 21, 23]
 else (bif Nat.ble i 3108 then .alpha [3, 4] [1, 17, 18, 19, 21, 24]
 else .alpha [3, 4] [1, 17, 18, 19, 23, 24])))
 else (bif Nat.ble i 3112 then (bif Nat.ble i 3110 then .alpha [3, 4] [1, 17, 18, 20, 21, 24]
 else (bif Nat.ble i 3111 then .alpha [3, 4] [1, 17, 18, 21, 22, 23]
 else .alpha [3, 4] [1, 17, 18, 21, 23, 24]))
 else (bif Nat.ble i 3113 then .alpha [3, 4] [1, 17, 19, 20, 21, 22]
 else (bif Nat.ble i 3114 then .alpha [3, 4] [1, 17, 19, 20, 21, 23]
 else .alpha [3, 4] [1, 17, 19, 20, 21, 24]))))
 else (bif Nat.ble i 3121 then (bif Nat.ble i 3118 then (bif Nat.ble i 3116 then .alpha [3, 4] [1, 17, 19, 20, 22, 23]
 else (bif Nat.ble i 3117 then .alpha [3, 4] [1, 17, 19, 20, 23, 24]
 else .alpha [3, 4] [1, 17, 19, 21, 22, 23]))
 else (bif Nat.ble i 3119 then .alpha [3, 4] [1, 17, 20, 21, 22, 23]
 else (bif Nat.ble i 3120 then .alpha [3, 4] [1, 17, 20, 21, 23, 24]
 else .alpha [3, 4] [1, 17, 20, 22, 23, 24])))
 else (bif Nat.ble i 3124 then (bif Nat.ble i 3122 then .alpha [3, 4] [1, 18, 19, 20, 23, 24]
 else (bif Nat.ble i 3123 then .alpha [3, 4] [1, 18, 19, 21, 23, 24]
 else .alpha [3, 4] [1, 19, 20, 21, 22, 23]))
 else (bif Nat.ble i 3125 then .alpha [3, 4] [1, 19, 20, 21, 23, 24]
 else (bif Nat.ble i 3126 then .alpha [3, 4] [2, 3, 19, 20, 21, 24]
 else .alpha [3, 4] [2, 3, 19, 20, 22, 23])))))
 else (bif Nat.ble i 3139 then (bif Nat.ble i 3133 then (bif Nat.ble i 3130 then (bif Nat.ble i 3128 then .alpha [3, 4] [2, 4, 17, 18, 22, 23]
 else (bif Nat.ble i 3129 then .alpha [3, 4] [2, 4, 17, 19, 22, 23]
 else .alpha [3, 4] [2, 4, 17, 19, 22, 24]))
 else (bif Nat.ble i 3131 then .alpha [3, 4] [2, 4, 17, 20, 21, 23]
 else (bif Nat.ble i 3132 then .alpha [3, 4] [2, 4, 17, 20, 21, 24]
 else .alpha [3, 4] [2, 4, 17, 20, 22, 23])))
 else (bif Nat.ble i 3136 then (bif Nat.ble i 3134 then .alpha [3, 4] [2, 4, 17, 20, 22, 24]
 else (bif Nat.ble i 3135 then .alpha [3, 4] [2, 4, 17, 20, 23, 24]
 else .alpha [3, 4] [2, 4, 18, 19, 21, 23]))
 else (bif Nat.ble i 3137 then .alpha [3, 4] [2, 4, 18, 19, 21, 24]
 else (bif Nat.ble i 3138 then .alpha [3, 4] [2, 4, 18, 19, 22, 23]
 else .alpha [3, 4] [2, 4, 18, 19, 22, 24]))))
 else (bif Nat.ble i 3145 then (bif Nat.ble i 3142 then (bif Nat.ble i 3140 then .alpha [3, 4] [2, 4, 18, 19, 23, 24]
 else (bif Nat.ble i 3141 then .alpha [3, 4] [2, 4, 18, 20, 21, 24]
 else .alpha [3, 4] [2, 4, 18, 20, 22, 23]))
 else (bif Nat.ble i 3143 then .alpha [3, 4] [2, 4, 18, 20, 22, 24]
 else (bif Nat.ble i 3144 then .alpha [3, 4] [2, 4, 18, 20, 23, 24]
 else .alpha [3, 4] [2, 4, 19, 20, 21, 22])))
 else (bif Nat.ble i 3148 then (bif Nat.ble i 3146 then .alpha [3, 4] [2, 4, 19, 20, 21, 23]
 else (bif Nat.ble i 3147 then .alpha [3, 4] [2, 4, 19, 20, 21, 24]
 else .alpha [3, 4] [2, 4, 19, 20, 22, 23]))
 else (bif Nat.ble i 3149 then .alpha [3, 4] [2, 4, 19, 20, 22, 24]
 else (bif Nat.ble i 3150 then .alpha [3, 4] [2, 4, 19, 20, 23, 24]
 else .alpha [3, 4] [2, 17, 18, 19, 21, 23]))))))

private def why1104 (i : Nat) : Reason :=
 (bif Nat.ble i 3175 then (bif Nat.ble i 3163 then (bif Nat.ble i 3157 then (bif Nat.ble i 3154 then (bif Nat.ble i 3152 then .alpha [3, 4] [2, 17, 18, 19, 21, 24]
 else (bif Nat.ble i 3153 then .alpha [3, 4] [2, 17, 18, 19, 22, 23]
 else .alpha [3, 4] [2, 17, 18, 19, 22, 24]))
 else (bif Nat.ble i 3155 then .alpha [3, 4] [2, 17, 18, 19, 23, 24]
 else (bif Nat.ble i 3156 then .alpha [3, 4] [2, 17, 18, 20, 21, 23]
 else .alpha [3, 4] [2, 17, 18, 20, 22, 24])))
 else (bif Nat.ble i 3160 then (bif Nat.ble i 3158 then .alpha [3, 4] [2, 17, 19, 20, 21, 22]
 else (bif Nat.ble i 3159 then .alpha [3, 4] [2, 17, 19, 20, 21, 23]
 else .alpha [3, 4] [2, 17, 19, 20, 21, 24]))
 else (bif Nat.ble i 3161 then .alpha [3, 4] [2, 17, 19, 20, 22, 23]
 else (bif Nat.ble i 3162 then .alpha [3, 4] [2, 17, 19, 20, 22, 24]
 else .alpha [3, 4] [2, 17, 19, 20, 23, 24]))))
 else (bif Nat.ble i 3169 then (bif Nat.ble i 3166 then (bif Nat.ble i 3164 then .alpha [3, 4] [2, 17, 19, 21, 23, 24]
 else (bif Nat.ble i 3165 then .alpha [3, 4] [2, 17, 20, 21, 22, 23]
 else .alpha [3, 4] [2, 17, 20, 21, 22, 24]))
 else (bif Nat.ble i 3167 then .alpha [3, 4] [2, 18, 19, 20, 21, 24]
 else (bif Nat.ble i 3168 then .alpha [3, 4] [2, 18, 19, 20, 22, 23]
 else .alpha [3, 4] [2, 18, 19, 20, 23, 24])))
 else (bif Nat.ble i 3172 then (bif Nat.ble i 3170 then .alpha [3, 4] [2, 18, 19, 21, 22, 23]
 else (bif Nat.ble i 3171 then .alpha [3, 4] [2, 18, 20, 21, 23, 24]
 else .alpha [3, 4] [2, 19, 20, 21, 22, 23]))
 else (bif Nat.ble i 3173 then .alpha [3, 4] [2, 19, 20, 21, 23, 24]
 else (bif Nat.ble i 3174 then .alpha [3, 4] [2, 19, 20, 22, 23, 24]
 else .alpha [3, 4] [3, 4, 17, 19, 21, 24])))))
 else (bif Nat.ble i 3187 then (bif Nat.ble i 3181 then (bif Nat.ble i 3178 then (bif Nat.ble i 3176 then .alpha [3, 4] [3, 4, 17, 19, 22, 24]
 else (bif Nat.ble i 3177 then .alpha [3, 4] [3, 4, 17, 19, 23, 24]
 else .alpha [3, 4] [3, 4, 17, 20, 22, 23]))
 else (bif Nat.ble i 3179 then .alpha [3, 4] [3, 4, 17, 20, 22, 24]
 else (bif Nat.ble i 3180 then .alpha [3, 4] [3, 4, 18, 19, 21, 24]
 else .alpha [3, 4] [3, 4, 18, 19, 22, 23])))
 else (bif Nat.ble i 3184 then (bif Nat.ble i 3182 then .alpha [3, 4] [3, 4, 18, 19, 22, 24]
 else (bif Nat.ble i 3183 then .alpha [3, 4] [3, 4, 18, 19, 23, 24]
 else .alpha [3, 4] [3, 4, 18, 20, 21, 23]))
 else (bif Nat.ble i 3185 then .alpha [3, 4] [3, 4, 18, 20, 21, 24]
 else (bif Nat.ble i 3186 then .alpha [3, 4] [3, 4, 18, 20, 22, 23]
 else .alpha [3, 4] [3, 4, 18, 20, 22, 24]))))
 else (bif Nat.ble i 3193 then (bif Nat.ble i 3190 then (bif Nat.ble i 3188 then .alpha [3, 4] [3, 4, 18, 20, 23, 24]
 else (bif Nat.ble i 3189 then .alpha [3, 4] [3, 4, 19, 20, 21, 22]
 else .alpha [3, 4] [3, 4, 19, 20, 21, 23]))
 else (bif Nat.ble i 3191 then .alpha [3, 4] [3, 4, 19, 20, 21, 24]
 else (bif Nat.ble i 3192 then .alpha [3, 4] [3, 4, 19, 20, 22, 23]
 else .alpha [3, 4] [3, 4, 19, 20, 22, 24])))
 else (bif Nat.ble i 3196 then (bif Nat.ble i 3194 then .alpha [3, 4] [3, 4, 19, 20, 23, 24]
 else (bif Nat.ble i 3195 then .alpha [3, 4] [3, 17, 18, 19, 22, 24]
 else .alpha [3, 4] [3, 17, 18, 19, 23, 24]))
 else (bif Nat.ble i 3197 then .alpha [3, 4] [3, 17, 18, 20, 21, 24]
 else (bif Nat.ble i 3198 then .alpha [3, 4] [3, 17, 18, 20, 22, 23]
 else .alpha [3, 4] [3, 17, 18, 20, 22, 24]))))))

private def why1152 (i : Nat) : Reason :=
 (bif Nat.ble i 3223 then (bif Nat.ble i 3211 then (bif Nat.ble i 3205 then (bif Nat.ble i 3202 then (bif Nat.ble i 3200 then .alpha [3, 4] [3, 17, 18, 21, 22, 24]
 else (bif Nat.ble i 3201 then .alpha [3, 4] [3, 17, 19, 20, 21, 24]
 else .alpha [3, 4] [3, 17, 19, 21, 22, 24]))
 else (bif Nat.ble i 3203 then .alpha [3, 4] [3, 17, 19, 22, 23, 24]
 else (bif Nat.ble i 3204 then .alpha [3, 4] [3, 18, 19, 20, 21, 22]
 else .alpha [3, 4] [3, 18, 19, 20, 21, 24])))
 else (bif Nat.ble i 3208 then (bif Nat.ble i 3206 then .alpha [3, 4] [3, 18, 19, 20, 22, 23]
 else (bif Nat.ble i 3207 then .alpha [3, 4] [3, 18, 19, 20, 22, 24]
 else .alpha [3, 4] [3, 18, 19, 20, 23, 24]))
 else (bif Nat.ble i 3209 then .alpha [3, 4] [3, 18, 19, 22, 23, 24]
 else (bif Nat.ble i 3210 then .alpha [3, 4] [3, 18, 20, 21, 22, 24]
 else .alpha [3, 4] [3, 18, 20, 22, 23, 24]))))
 else (bif Nat.ble i 3217 then (bif Nat.ble i 3214 then (bif Nat.ble i 3212 then .alpha [3, 4] [3, 19, 20, 21, 22, 23]
 else (bif Nat.ble i 3213 then .alpha [3, 4] [3, 19, 20, 21, 22, 24]
 else .alpha [3, 4] [3, 19, 20, 21, 23, 24]))
 else (bif Nat.ble i 3215 then .alpha [3, 4] [3, 19, 20, 22, 23, 24]
 else (bif Nat.ble i 3216 then .alpha [3, 4] [4, 17, 18, 19, 22, 24]
 else .alpha [3, 4] [4, 17, 18, 20, 21, 22])))
 else (bif Nat.ble i 3220 then (bif Nat.ble i 3218 then .alpha [3, 4] [4, 17, 18, 21, 22, 24]
 else (bif Nat.ble i 3219 then .alpha [3, 4] [4, 17, 19, 20, 22, 23]
 else .alpha [3, 4] [4, 17, 19, 20, 23, 24]))
 else (bif Nat.ble i 3221 then .alpha [3, 4] [4, 17, 20, 22, 23, 24]
 else (bif Nat.ble i 3222 then .alpha [3, 4] [4, 18, 19, 20, 22, 23]
 else .alpha [3, 4] [4, 18, 19, 20, 22, 24])))))
 else (bif Nat.ble i 3235 then (bif Nat.ble i 3229 then (bif Nat.ble i 3226 then (bif Nat.ble i 3224 then .alpha [3, 4] [4, 18, 19, 20, 23, 24]
 else (bif Nat.ble i 3225 then .alpha [3, 4] [4, 18, 19, 21, 22, 24]
 else .alpha [3, 4] [4, 18, 19, 21, 23, 24]))
 else (bif Nat.ble i 3227 then .alpha [3, 4] [4, 18, 19, 22, 23, 24]
 else (bif Nat.ble i 3228 then .alpha [3, 4] [4, 18, 20, 21, 22, 23]
 else .alpha [3, 4] [4, 18, 20, 22, 23, 24])))
 else (bif Nat.ble i 3232 then (bif Nat.ble i 3230 then .alpha [3, 4] [4, 19, 20, 21, 22, 23]
 else (bif Nat.ble i 3231 then .alpha [3, 4] [4, 19, 20, 21, 22, 24]
 else .alpha [3, 4] [4, 19, 20, 21, 23, 24]))
 else (bif Nat.ble i 3233 then .alpha [3, 4] [4, 19, 20, 22, 23, 24]
 else (bif Nat.ble i 3234 then .alpha [3, 4] [17, 18, 19, 20, 21, 24]
 else .alpha [3, 4] [17, 18, 19, 20, 22, 23]))))
 else (bif Nat.ble i 3241 then (bif Nat.ble i 3238 then (bif Nat.ble i 3236 then .alpha [3, 4] [17, 18, 19, 20, 22, 24]
 else (bif Nat.ble i 3237 then .alpha [3, 4] [17, 18, 19, 20, 23, 24]
 else .alpha [3, 4] [17, 18, 20, 21, 22, 23]))
 else (bif Nat.ble i 3239 then .alpha [3, 4] [17, 18, 20, 21, 22, 24]
 else (bif Nat.ble i 3240 then .alpha [3, 4] [17, 19, 20, 21, 23, 24]
 else .alpha [3, 4] [17, 20, 21, 22, 23, 24])))
 else (bif Nat.ble i 3244 then (bif Nat.ble i 3242 then .alpha [3, 4] [18, 19, 20, 21, 23, 24]
 else (bif Nat.ble i 3243 then .alpha [3, 4] [18, 19, 20, 22, 23, 24]
 else .alpha [3, 4] [18, 20, 21, 22, 23, 24]))
 else (bif Nat.ble i 3245 then .alpha [3, 4] [19, 20, 21, 22, 23, 24]
 else (bif Nat.ble i 3246 then .alpha [3, 5] [0, 1, 17, 18, 25, 26]
 else .alpha [3, 5] [0, 2, 17, 18, 25, 26]))))))

private def why1200 (i : Nat) : Reason :=
 (bif Nat.ble i 3271 then (bif Nat.ble i 3259 then (bif Nat.ble i 3253 then (bif Nat.ble i 3250 then (bif Nat.ble i 3248 then .alpha [3, 5] [0, 2, 17, 19, 25, 26]
 else (bif Nat.ble i 3249 then .alpha [3, 5] [0, 2, 17, 19, 25, 27]
 else .alpha [3, 5] [0, 2, 17, 19, 26, 27]))
 else (bif Nat.ble i 3251 then .alpha [3, 5] [0, 2, 18, 19, 25, 26]
 else (bif Nat.ble i 3252 then .alpha [3, 5] [0, 3, 17, 18, 25, 26]
 else .alpha [3, 5] [0, 3, 17, 19, 25, 26])))
 else (bif Nat.ble i 3256 then (bif Nat.ble i 3254 then .alpha [3, 5] [0, 3, 18, 19, 25, 26]
 else (bif Nat.ble i 3255 then .alpha [3, 5] [0, 4, 17, 18, 25, 26]
 else .alpha [3, 5] [0, 4, 18, 19, 25, 26]))
 else (bif Nat.ble i 3257 then .alpha [3, 5] [0, 17, 18, 19, 25, 26]
 else (bif Nat.ble i 3258 then .alpha [3, 5] [0, 17, 18, 19, 25, 27]
 else .alpha [3, 5] [0, 17, 18, 19, 26, 27]))))
 else (bif Nat.ble i 3265 then (bif Nat.ble i 3262 then (bif Nat.ble i 3260 then .alpha [3, 5] [0, 17, 18, 25, 26, 27]
 else (bif Nat.ble i 3261 then .alpha [3, 5] [0, 17, 19, 25, 26, 27]
 else .alpha [3, 5] [0, 18, 19, 25, 26, 27]))
 else (bif Nat.ble i 3263 then .alpha [3, 5] [1, 2, 17, 19, 25, 27]
 else (bif Nat.ble i 3264 then .alpha [3, 5] [1, 2, 17, 19, 27, 28]
 else .alpha [3, 5] [1, 2, 17, 20, 25, 27])))
 else (bif Nat.ble i 3268 then (bif Nat.ble i 3266 then .alpha [3, 5] [1, 2, 17, 20, 26, 27]
 else (bif Nat.ble i 3267 then .alpha [3, 5] [1, 2, 19, 20, 25, 27]
 else .alpha [3, 5] [1, 2, 19, 20, 27, 28]))
 else (bif Nat.ble i 3269 then .alpha [3, 5] [1, 3, 17, 18, 25, 27]
 else (bif Nat.ble i 3270 then .alpha [3, 5] [1, 3, 17, 18, 26, 27]
 else .alpha [3, 5] [1, 3, 17, 20, 25, 26])))))
 else (bif Nat.ble i 3283 then (bif Nat.ble i 3277 then (bif Nat.ble i 3274 then (bif Nat.ble i 3272 then .alpha [3, 5] [1, 3, 17, 20, 25, 27]
 else (bif Nat.ble i 3273 then .alpha [3, 5] [1, 3, 17, 20, 25, 28]
 else .alpha [3, 5] [1, 3, 17, 20, 26, 27]))
 else (bif Nat.ble i 3275 then .alpha [3, 5] [1, 3, 17, 20, 27, 28]
 else (bif Nat.ble i 3276 then .alpha [3, 5] [1, 3, 18, 19, 25, 27]
 else .alpha [3, 5] [1, 3, 18, 19, 25, 28])))
 else (bif Nat.ble i 3280 then (bif Nat.ble i 3278 then .alpha [3, 5] [1, 3, 18, 19, 26, 27]
 else (bif Nat.ble i 3279 then .alpha [3, 5] [1, 3, 18, 20, 25, 26]
 else .alpha [3, 5] [1, 3, 18, 20, 25, 27]))
 else (bif Nat.ble i 3281 then .alpha [3, 5] [1, 3, 18, 20, 25, 28]
 else (bif Nat.ble i 3282 then .alpha [3, 5] [1, 3, 18, 20, 26, 27]
 else .alpha [3, 5] [1, 3, 19, 20, 25, 27]))))
 else (bif Nat.ble i 3289 then (bif Nat.ble i 3286 then (bif Nat.ble i 3284 then .alpha [3, 5] [1, 3, 19, 20, 26, 27]
 else (bif Nat.ble i 3285 then .alpha [3, 5] [1, 3, 19, 20, 27, 28]
 else .alpha [3, 5] [1, 4, 17, 18, 25, 27]))
 else (bif Nat.ble i 3287 then .alpha [3, 5] [1, 4, 17, 18, 26, 27]
 else (bif Nat.ble i 3288 then .alpha [3, 5] [1, 4, 17, 20, 25, 28]
 else .alpha [3, 5] [1, 4, 17, 20, 26, 27])))
 else (bif Nat.ble i 3292 then (bif Nat.ble i 3290 then .alpha [3, 5] [1, 4, 18, 20, 25, 27]
 else (bif Nat.ble i 3291 then .alpha [3, 5] [1, 4, 18, 20, 25, 28]
 else .alpha [3, 5] [1, 4, 18, 20, 26, 27]))
 else (bif Nat.ble i 3293 then .alpha [3, 5] [1, 17, 18, 20, 25, 27]
 else (bif Nat.ble i 3294 then .alpha [3, 5] [1, 17, 18, 20, 25, 28]
 else .alpha [3, 5] [1, 17, 18, 20, 26, 27]))))))

private def why1248 (i : Nat) : Reason :=
 (bif Nat.ble i 3319 then (bif Nat.ble i 3307 then (bif Nat.ble i 3301 then (bif Nat.ble i 3298 then (bif Nat.ble i 3296 then .alpha [3, 5] [1, 17, 18, 25, 26, 27]
 else (bif Nat.ble i 3297 then .alpha [3, 5] [1, 17, 19, 20, 25, 27]
 else .alpha [3, 5] [1, 17, 19, 20, 26, 27]))
 else (bif Nat.ble i 3299 then .alpha [3, 5] [1, 17, 19, 20, 27, 28]
 else (bif Nat.ble i 3300 then .alpha [3, 5] [1, 17, 20, 25, 26, 27]
 else .alpha [3, 5] [1, 18, 20, 25, 26, 27])))
 else (bif Nat.ble i 3304 then (bif Nat.ble i 3302 then .alpha [3, 5] [1, 19, 20, 25, 27, 28]
 else (bif Nat.ble i 3303 then .alpha [3, 5] [2, 3, 17, 19, 25, 28]
 else .alpha [3, 5] [2, 3, 17, 19, 26, 28]))
 else (bif Nat.ble i 3305 then .alpha [3, 5] [2, 3, 17, 19, 27, 28]
 else (bif Nat.ble i 3306 then .alpha [3, 5] [2, 3, 17, 20, 25, 28]
 else .alpha [3, 5] [2, 3, 18, 19, 25, 28]))))
 else (bif Nat.ble i 3313 then (bif Nat.ble i 3310 then (bif Nat.ble i 3308 then .alpha [3, 5] [2, 3, 18, 20, 25, 28]
 else (bif Nat.ble i 3309 then .alpha [3, 5] [2, 3, 19, 20, 25, 28]
 else .alpha [3, 5] [2, 3, 19, 20, 26, 28]))
 else (bif Nat.ble i 3311 then .alpha [3, 5] [2, 3, 19, 20, 27, 28]
 else (bif Nat.ble i 3312 then .alpha [3, 5] [2, 4, 17, 19, 25, 28]
 else .alpha [3, 5] [2, 4, 17, 19, 26, 28])))
 else (bif Nat.ble i 3316 then (bif Nat.ble i 3314 then .alpha [3, 5] [2, 4, 17, 19, 27, 28]
 else (bif Nat.ble i 3315 then .alpha [3, 5] [2, 4, 17, 20, 25, 27]
 else .alpha [3, 5] [2, 4, 17, 20, 25, 28]))
 else (bif Nat.ble i 3317 then .alpha [3, 5] [2, 4, 17, 20, 26, 27]
 else (bif Nat.ble i 3318 then .alpha [3, 5] [2, 4, 17, 20, 26, 28]
 else .alpha [3, 5] [2, 4, 18, 19, 25, 27])))))
 else (bif Nat.ble i 3331 then (bif Nat.ble i 3325 then (bif Nat.ble i 3322 then (bif Nat.ble i 3320 then .alpha [3, 5] [2, 4, 18, 19, 25, 28]
 else (bif Nat.ble i 3321 then .alpha [3, 5] [2, 4, 18, 19, 26, 27]
 else .alpha [3, 5] [2, 4, 18, 19, 26, 28]))
 else (bif Nat.ble i 3323 then .alpha [3, 5] [2, 4, 18, 19, 27, 28]
 else (bif Nat.ble i 3324 then .alpha [3, 5] [2, 4, 18, 20, 25, 27]
 else .alpha [3, 5] [2, 4, 18, 20, 25, 28])))
 else (bif Nat.ble i 3328 then (bif Nat.ble i 3326 then .alpha [3, 5] [2, 4, 18, 20, 26, 27]
 else (bif Nat.ble i 3327 then .alpha [3, 5] [2, 4, 18, 20, 26, 28]
 else .alpha [3, 5] [2, 4, 18, 20, 27, 28]))
 else (bif Nat.ble i 3329 then .alpha [3, 5] [2, 4, 19, 20, 25, 28]
 else (bif Nat.ble i 3330 then .alpha [3, 5] [2, 4, 19, 20, 26, 28]
 else .alpha [3, 5] [2, 4, 19, 20, 27, 28]))))
 else (bif Nat.ble i 3337 then (bif Nat.ble i 3334 then (bif Nat.ble i 3332 then .alpha [3, 5] [2, 17, 18, 19, 25, 28]
 else (bif Nat.ble i 3333 then .alpha [3, 5] [2, 17, 18, 19, 26, 27]
 else .alpha [3, 5] [2, 17, 18, 19, 26, 28]))
 else (bif Nat.ble i 3335 then .alpha [3, 5] [2, 17, 18, 20, 25, 28]
 else (bif Nat.ble i 3336 then .alpha [3, 5] [2, 17, 19, 20, 25, 28]
 else .alpha [3, 5] [2, 17, 19, 20, 26, 27])))
 else (bif Nat.ble i 3340 then (bif Nat.ble i 3338 then .alpha [3, 5] [2, 17, 19, 20, 27, 28]
 else (bif Nat.ble i 3339 then .alpha [3, 5] [2, 17, 19, 25, 26, 28]
 else .alpha [3, 5] [2, 18, 19, 20, 27, 28]))
 else (bif Nat.ble i 3341 then .alpha [3, 5] [2, 18, 19, 25, 26, 28]
 else (bif Nat.ble i 3342 then .alpha [3, 5] [2, 18, 19, 26, 27, 28]
 else .alpha [3, 5] [2, 19, 20, 25, 26, 28]))))))

private def why1296 (i : Nat) : Reason :=
 (bif Nat.ble i 3367 then (bif Nat.ble i 3355 then (bif Nat.ble i 3349 then (bif Nat.ble i 3346 then (bif Nat.ble i 3344 then .alpha [3, 5] [2, 19, 20, 25, 27, 28]
 else (bif Nat.ble i 3345 then .alpha [3, 5] [2, 19, 20, 26, 27, 28]
 else .alpha [3, 5] [3, 4, 17, 19, 26, 27]))
 else (bif Nat.ble i 3347 then .alpha [3, 5] [3, 4, 17, 20, 26, 27]
 else (bif Nat.ble i 3348 then .alpha [3, 5] [3, 4, 18, 19, 26, 28]
 else .alpha [3, 5] [3, 4, 18, 19, 27, 28])))
 else (bif Nat.ble i 3352 then (bif Nat.ble i 3350 then .alpha [3, 5] [3, 4, 18, 20, 25, 28]
 else (bif Nat.ble i 3351 then .alpha [3, 5] [3, 4, 18, 20, 26, 27]
 else .alpha [3, 5] [3, 4, 18, 20, 26, 28]))
 else (bif Nat.ble i 3353 then .alpha [3, 5] [3, 4, 18, 20, 27, 28]
 else (bif Nat.ble i 3354 then .alpha [3, 5] [3, 4, 19, 20, 25, 27]
 else .alpha [3, 5] [3, 4, 19, 20, 25, 28]))))
 else (bif Nat.ble i 3361 then (bif Nat.ble i 3358 then (bif Nat.ble i 3356 then .alpha [3, 5] [3, 4, 19, 20, 26, 27]
 else (bif Nat.ble i 3357 then .alpha [3, 5] [3, 4, 19, 20, 26, 28]
 else .alpha [3, 5] [3, 4, 19, 20, 27, 28]))
 else (bif Nat.ble i 3359 then .alpha [3, 5] [3, 17, 18, 20, 27, 28]
 else (bif Nat.ble i 3360 then .alpha [3, 5] [3, 17, 19, 20, 25, 28]
 else .alpha [3, 5] [3, 17, 19, 20, 26, 28])))
 else (bif Nat.ble i 3364 then (bif Nat.ble i 3362 then .alpha [3, 5] [3, 17, 20, 25, 26, 28]
 else (bif Nat.ble i 3363 then .alpha [3, 5] [3, 17, 20, 25, 27, 28]
 else .alpha [3, 5] [3, 17, 20, 26, 27, 28]))
 else (bif Nat.ble i 3365 then .alpha [3, 5] [3, 18, 19, 20, 25, 28]
 else (bif Nat.ble i 3366 then .alpha [3, 5] [3, 18, 19, 20, 26, 28]
 else .alpha [3, 5] [3, 18, 19, 20, 27, 28])))))
 else (bif Nat.ble i 3379 then (bif Nat.ble i 3373 then (bif Nat.ble i 3370 then (bif Nat.ble i 3368 then .alpha [3, 5] [3, 18, 20, 25, 26, 28]
 else (bif Nat.ble i 3369 then .alpha [3, 5] [3, 18, 20, 25, 27, 28]
 else .alpha [3, 5] [3, 19, 20, 25, 26, 27]))
 else (bif Nat.ble i 3371 then .alpha [3, 5] [3, 19, 20, 25, 26, 28]
 else (bif Nat.ble i 3372 then .alpha [3, 5] [3, 19, 20, 25, 27, 28]
 else .alpha [3, 5] [3, 19, 20, 26, 27, 28])))
 else (bif Nat.ble i 3376 then (bif Nat.ble i 3374 then .alpha [3, 5] [4, 17, 18, 20, 25, 27]
 else (bif Nat.ble i 3375 then .alpha [3, 5] [4, 17, 18, 20, 26, 28]
 else .alpha [3, 5] [4, 17, 19, 20, 25, 27]))
 else (bif Nat.ble i 3377 then .alpha [3, 5] [4, 17, 19, 20, 26, 28]
 else (bif Nat.ble i 3378 then .alpha [3, 5] [4, 17, 19, 20, 27, 28]
 else .alpha [3, 5] [4, 17, 20, 26, 27, 28]))))
 else (bif Nat.ble i 3385 then (bif Nat.ble i 3382 then (bif Nat.ble i 3380 then .alpha [3, 5] [4, 18, 19, 20, 25, 27]
 else (bif Nat.ble i 3381 then .alpha [3, 5] [4, 18, 19, 20, 25, 28]
 else .alpha [3, 5] [4, 18, 19, 20, 26, 27]))
 else (bif Nat.ble i 3383 then .alpha [3, 5] [4, 18, 19, 20, 26, 28]
 else (bif Nat.ble i 3384 then .alpha [3, 5] [4, 18, 19, 20, 27, 28]
 else .alpha [3, 5] [4, 18, 19, 25, 26, 28])))
 else (bif Nat.ble i 3388 then (bif Nat.ble i 3386 then .alpha [3, 5] [4, 18, 19, 26, 27, 28]
 else (bif Nat.ble i 3387 then .alpha [3, 5] [4, 18, 20, 25, 26, 27]
 else .alpha [3, 5] [4, 18, 20, 26, 27, 28]))
 else (bif Nat.ble i 3389 then .alpha [3, 5] [4, 19, 20, 25, 27, 28]
 else (bif Nat.ble i 3390 then .alpha [3, 5] [4, 19, 20, 26, 27, 28]
 else .alpha [3, 5] [17, 18, 19, 20, 27, 28]))))))

private def why1344 (i : Nat) : Reason :=
 (bif Nat.ble i 3415 then (bif Nat.ble i 3403 then (bif Nat.ble i 3397 then (bif Nat.ble i 3394 then (bif Nat.ble i 3392 then .alpha [3, 5] [19, 20, 25, 26, 27, 28]
 else (bif Nat.ble i 3393 then .alpha [4, 5] [0, 1, 21, 22, 25, 26]
 else .alpha [4, 5] [0, 2, 21, 22, 25, 26]))
 else (bif Nat.ble i 3395 then .alpha [4, 5] [0, 2, 21, 23, 25, 26]
 else (bif Nat.ble i 3396 then .alpha [4, 5] [0, 2, 22, 23, 26, 27]
 else .alpha [4, 5] [0, 3, 21, 22, 25, 26])))
 else (bif Nat.ble i 3400 then (bif Nat.ble i 3398 then .alpha [4, 5] [0, 4, 21, 22, 25, 26]
 else (bif Nat.ble i 3399 then .alpha [4, 5] [1, 2, 21, 23, 25, 27]
 else .alpha [4, 5] [1, 2, 21, 23, 27, 28]))
 else (bif Nat.ble i 3401 then .alpha [4, 5] [1, 2, 23, 24, 25, 27]
 else (bif Nat.ble i 3402 then .alpha [4, 5] [1, 2, 23, 24, 26, 27]
 else .alpha [4, 5] [1, 2, 23, 24, 27, 28]))))
 else (bif Nat.ble i 3409 then (bif Nat.ble i 3406 then (bif Nat.ble i 3404 then .alpha [4, 5] [1, 3, 21, 23, 25, 28]
 else (bif Nat.ble i 3405 then .alpha [4, 5] [1, 3, 21, 24, 25, 27]
 else .alpha [4, 5] [1, 3, 22, 23, 25, 27]))
 else (bif Nat.ble i 3407 then .alpha [4, 5] [1, 3, 22, 23, 25, 28]
 else (bif Nat.ble i 3408 then .alpha [4, 5] [1, 3, 22, 23, 26, 27]
 else .alpha [4, 5] [1, 3, 22, 23, 27, 28])))
 else (bif Nat.ble i 3412 then (bif Nat.ble i 3410 then .alpha [4, 5] [1, 3, 23, 24, 25, 27]
 else (bif Nat.ble i 3411 then .alpha [4, 5] [1, 3, 23, 24, 26, 27]
 else .alpha [4, 5] [1, 3, 23, 24, 27, 28]))
 else (bif Nat.ble i 3413 then .alpha [4, 5] [1, 21, 23, 24, 25, 27]
 else (bif Nat.ble i 3414 then .alpha [4, 5] [1, 21, 23, 24, 26, 27]
 else .alpha [4, 5] [1, 21, 23, 24, 27, 28])))))
 else (bif Nat.ble i 3427 then (bif Nat.ble i 3421 then (bif Nat.ble i 3418 then (bif Nat.ble i 3416 then .alpha [4, 5] [1, 22, 23, 24, 27, 28]
 else (bif Nat.ble i 3417 then .alpha [4, 5] [1, 23, 24, 25, 27, 28]
 else .alpha [4, 5] [1, 23, 24, 26, 27, 28]))
 else (bif Nat.ble i 3419 then .alpha [4, 5] [2, 3, 22, 23, 25, 28]
 else (bif Nat.ble i 3420 then .alpha [4, 5] [2, 4, 21, 23, 25, 28]
 else .alpha [4, 5] [2, 4, 21, 23, 26, 27])))
 else (bif Nat.ble i 3424 then (bif Nat.ble i 3422 then .alpha [4, 5] [2, 4, 21, 23, 27, 28]
 else (bif Nat.ble i 3423 then .alpha [4, 5] [2, 4, 21, 24, 26, 27]
 else .alpha [4, 5] [2, 4, 21, 24, 26, 28]))
 else (bif Nat.ble i 3425 then .alpha [4, 5] [2, 4, 21, 24, 27, 28]
 else (bif Nat.ble i 3426 then .alpha [4, 5] [2, 4, 22, 23, 26, 28]
 else .alpha [4, 5] [2, 4, 22, 23, 27, 28]))))
 else (bif Nat.ble i 3433 then (bif Nat.ble i 3430 then (bif Nat.ble i 3428 then .alpha [4, 5] [2, 4, 22, 24, 25, 28]
 else (bif Nat.ble i 3429 then .alpha [4, 5] [2, 4, 23, 24, 25, 27]
 else .alpha [4, 5] [2, 4, 23, 24, 25, 28]))
 else (bif Nat.ble i 3431 then .alpha [4, 5] [2, 4, 23, 24, 26, 28]
 else (bif Nat.ble i 3432 then .alpha [4, 5] [2, 4, 23, 24, 27, 28]
 else .alpha [4, 5] [2, 21, 22, 23, 26, 27])))
 else (bif Nat.ble i 3436 then (bif Nat.ble i 3434 then .alpha [4, 5] [2, 21, 22, 23, 26, 28]
 else (bif Nat.ble i 3435 then .alpha [4, 5] [2, 21, 23, 24, 26, 27]
 else .alpha [4, 5] [2, 22, 23, 24, 25, 28]))
 else (bif Nat.ble i 3437 then .alpha [4, 5] [2, 22, 23, 24, 27, 28]
 else (bif Nat.ble i 3438 then .alpha [4, 5] [2, 23, 24, 25, 27, 28]
 else .alpha [4, 5] [2, 23, 24, 26, 27, 28]))))))

private def why1392 (i : Nat) : Reason :=
 (bif Nat.ble i 3463 then (bif Nat.ble i 3451 then (bif Nat.ble i 3445 then (bif Nat.ble i 3442 then (bif Nat.ble i 3440 then .alpha [4, 5] [3, 4, 21, 23, 26, 27]
 else (bif Nat.ble i 3441 then .alpha [4, 5] [3, 4, 22, 23, 26, 28]
 else .alpha [4, 5] [3, 4, 22, 24, 26, 27]))
 else (bif Nat.ble i 3443 then .alpha [4, 5] [3, 4, 22, 24, 26, 28]
 else (bif Nat.ble i 3444 then .alpha [4, 5] [3, 4, 22, 24, 27, 28]
 else .alpha [4, 5] [3, 4, 23, 24, 26, 28])))
 else (bif Nat.ble i 3448 then (bif Nat.ble i 3446 then .alpha [4, 5] [3, 4, 23, 24, 27, 28]
 else (bif Nat.ble i 3447 then .alpha [4, 5] [3, 21, 22, 24, 26, 27]
 else .alpha [4, 5] [3, 22, 23, 24, 26, 27]))
 else (bif Nat.ble i 3449 then .alpha [4, 5] [3, 22, 23, 24, 27, 28]
 else (bif Nat.ble i 3450 then .alpha [4, 5] [3, 22, 23, 25, 26, 28]
 else .alpha [4, 5] [3, 22, 24, 25, 26, 28]))))
 else (bif Nat.ble i 3457 then (bif Nat.ble i 3454 then (bif Nat.ble i 3452 then .alpha [4, 5] [3, 23, 24, 25, 26, 27]
 else (bif Nat.ble i 3453 then .alpha [4, 5] [3, 23, 24, 25, 26, 28]
 else .alpha [4, 5] [3, 23, 24, 25, 27, 28]))
 else (bif Nat.ble i 3455 then .alpha [4, 5] [3, 23, 24, 26, 27, 28]
 else (bif Nat.ble i 3456 then .alpha [4, 5] [4, 21, 22, 24, 25, 28]
 else .alpha [4, 5] [4, 21, 22, 24, 26, 28])))
 else (bif Nat.ble i 3460 then (bif Nat.ble i 3458 then .alpha [4, 5] [4, 21, 22, 24, 27, 28]
 else (bif Nat.ble i 3459 then .alpha [4, 5] [4, 21, 22, 26, 27, 28]
 else .alpha [4, 5] [4, 21, 23, 24, 27, 28]))
 else (bif Nat.ble i 3461 then .alpha [4, 5] [4, 22, 23, 24, 26, 28]
 else (bif Nat.ble i 3462 then .alpha [4, 5] [4, 22, 23, 24, 27, 28]
 else .alpha [4, 5] [4, 22, 23, 26, 27, 28])))))
 else (bif Nat.ble i 3475 then (bif Nat.ble i 3469 then (bif Nat.ble i 3466 then (bif Nat.ble i 3464 then .alpha [4, 5] [4, 22, 24, 25, 26, 28]
 else (bif Nat.ble i 3465 then .alpha [4, 5] [4, 22, 24, 26, 27, 28]
 else .alpha [4, 5] [4, 23, 24, 25, 27, 28]))
 else (bif Nat.ble i 3467 then .alpha [4, 5] [4, 23, 24, 26, 27, 28]
 else (bif Nat.ble i 3468 then .alpha [4, 5] [22, 23, 24, 26, 27, 28]
 else .alpha [4, 5] [23, 24, 25, 26, 27, 28])))
 else (bif Nat.ble i 3472 then (bif Nat.ble i 3470 then .alpha [0, 1, 2] [0, 5, 6, 9, 11, 13, 14]
 else (bif Nat.ble i 3471 then .alpha [0, 1, 2] [0, 5, 6, 9, 11, 14, 15]
 else .alpha [0, 1, 2] [1, 5, 6, 9, 12, 13, 16]))
 else (bif Nat.ble i 3473 then .alpha [0, 1, 2] [0, 5, 6, 10, 11, 13, 15]
 else (bif Nat.ble i 3474 then .alpha [0, 1, 2] [1, 5, 6, 10, 12, 13, 16]
 else .alpha [0, 1, 2] [1, 5, 6, 10, 12, 14, 16]))))
 else (bif Nat.ble i 3481 then (bif Nat.ble i 3478 then (bif Nat.ble i 3476 then .alpha [0, 1, 2] [0, 5, 7, 9, 10, 13, 14]
 else (bif Nat.ble i 3477 then .alpha [0, 1, 2] [0, 5, 7, 9, 10, 14, 15]
 else .alpha [0, 1, 2] [0, 5, 7, 9, 11, 13, 15]))
 else (bif Nat.ble i 3479 then .alpha [0, 1, 2] [0, 5, 7, 9, 11, 14, 15]
 else (bif Nat.ble i 3480 then .alpha [0, 1, 2] [2, 5, 7, 9, 12, 13, 16]
 else .alpha [0, 1, 2] [2, 5, 7, 9, 12, 14, 16])))
 else (bif Nat.ble i 3484 then (bif Nat.ble i 3482 then .alpha [0, 1, 2] [0, 5, 7, 10, 11, 14, 15]
 else (bif Nat.ble i 3483 then .alpha [0, 1, 2] [2, 5, 7, 10, 12, 13, 16]
 else .alpha [0, 1, 2] [2, 5, 7, 11, 12, 13, 16]))
 else (bif Nat.ble i 3485 then .alpha [0, 1, 2] [1, 5, 8, 9, 10, 13, 16]
 else (bif Nat.ble i 3486 then .alpha [0, 1, 2] [2, 5, 8, 9, 10, 13, 16]
 else .alpha [0, 1, 2] [2, 5, 8, 9, 11, 13, 16]))))))

private def why1440 (i : Nat) : Reason :=
 (bif Nat.ble i 3511 then (bif Nat.ble i 3499 then (bif Nat.ble i 3493 then (bif Nat.ble i 3490 then (bif Nat.ble i 3488 then .alpha [0, 1, 2] [2, 5, 8, 9, 11, 14, 16]
 else (bif Nat.ble i 3489 then .alpha [0, 1, 2] [1, 5, 8, 9, 12, 13, 14]
 else .alpha [0, 1, 2] [2, 5, 8, 9, 12, 13, 15]))
 else (bif Nat.ble i 3491 then .alpha [0, 1, 2] [1, 5, 8, 9, 12, 13, 16]
 else (bif Nat.ble i 3492 then .alpha [0, 1, 2] [3, 5, 8, 9, 12, 14, 15]
 else .alpha [0, 1, 2] [2, 5, 8, 9, 12, 14, 16])))
 else (bif Nat.ble i 3496 then (bif Nat.ble i 3494 then .alpha [0, 1, 2] [4, 5, 8, 10, 11, 14, 15]
 else (bif Nat.ble i 3495 then .alpha [0, 1, 2] [4, 5, 8, 10, 11, 14, 16]
 else .alpha [0, 1, 2] [3, 5, 8, 10, 11, 15, 16]))
 else (bif Nat.ble i 3497 then .alpha [0, 1, 2] [4, 5, 8, 10, 11, 15, 16]
 else (bif Nat.ble i 3498 then .alpha [0, 1, 2] [1, 5, 8, 10, 12, 13, 14]
 else .alpha [0, 1, 2] [1, 5, 8, 10, 12, 13, 16]))))
 else (bif Nat.ble i 3505 then (bif Nat.ble i 3502 then (bif Nat.ble i 3500 then .alpha [0, 1, 2] [2, 5, 8, 10, 12, 13, 16]
 else (bif Nat.ble i 3501 then .alpha [0, 1, 2] [3, 5, 8, 11, 12, 13, 15]
 else .alpha [0, 1, 2] [2, 5, 8, 11, 12, 13, 16]))
 else (bif Nat.ble i 3503 then .alpha [0, 1, 2] [0, 6, 7, 9, 10, 13, 14]
 else (bif Nat.ble i 3504 then .alpha [0, 1, 2] [0, 6, 7, 9, 11, 13, 14]
 else .alpha [0, 1, 2] [0, 6, 7, 9, 11, 14, 15])))
 else (bif Nat.ble i 3508 then (bif Nat.ble i 3506 then .alpha [0, 1, 2] [3, 6, 7, 9, 12, 14, 15]
 else (bif Nat.ble i 3507 then .alpha [0, 1, 2] [0, 6, 7, 10, 11, 13, 14]
 else .alpha [0, 1, 2] [0, 6, 7, 10, 11, 13, 15]))
 else (bif Nat.ble i 3509 then .alpha [0, 1, 2] [3, 6, 7, 10, 11, 13, 16]
 else (bif Nat.ble i 3510 then .alpha [0, 1, 2] [0, 6, 7, 10, 11, 14, 15]
 else .alpha [0, 1, 2] [4, 6, 7, 10, 11, 14, 16])))))
 else (bif Nat.ble i 3523 then (bif Nat.ble i 3517 then (bif Nat.ble i 3514 then (bif Nat.ble i 3512 then .alpha [0, 1, 2] [3, 6, 7, 10, 12, 14, 16]
 else (bif Nat.ble i 3513 then .alpha [0, 1, 2] [3, 6, 7, 10, 12, 15, 16]
 else .alpha [0, 1, 2] [3, 6, 7, 11, 12, 14, 16]))
 else (bif Nat.ble i 3515 then .alpha [0, 1, 2] [3, 6, 7, 11, 12, 15, 16]
 else (bif Nat.ble i 3516 then .alpha [0, 1, 2] [4, 6, 7, 11, 12, 15, 16]
 else .alpha [0, 1, 2] [1, 6, 8, 9, 10, 13, 16])))
 else (bif Nat.ble i 3520 then (bif Nat.ble i 3518 then .alpha [0, 1, 2] [1, 6, 8, 9, 10, 14, 16]
 else (bif Nat.ble i 3519 then .alpha [0, 1, 2] [1, 6, 8, 9, 12, 13, 14]
 else .alpha [0, 1, 2] [1, 6, 8, 9, 12, 13, 16]))
 else (bif Nat.ble i 3521 then .alpha [0, 1, 2] [1, 6, 8, 9, 12, 14, 16]
 else (bif Nat.ble i 3522 then .alpha [0, 1, 2] [3, 6, 8, 10, 11, 14, 16]
 else .alpha [0, 1, 2] [3, 6, 8, 10, 11, 15, 16]))))
 else (bif Nat.ble i 3529 then (bif Nat.ble i 3526 then (bif Nat.ble i 3524 then .alpha [0, 1, 2] [1, 6, 8, 10, 12, 13, 16]
 else (bif Nat.ble i 3525 then .alpha [0, 1, 2] [3, 6, 8, 10, 12, 14, 15]
 else .alpha [0, 1, 2] [1, 6, 8, 10, 12, 14, 16]))
 else (bif Nat.ble i 3527 then .alpha [0, 1, 2] [3, 6, 8, 10, 12, 14, 16]
 else (bif Nat.ble i 3528 then .alpha [0, 1, 2] [3, 6, 8, 10, 12, 15, 16]
 else .alpha [0, 1, 2] [3, 6, 8, 11, 12, 14, 15])))
 else (bif Nat.ble i 3532 then (bif Nat.ble i 3530 then .alpha [0, 1, 2] [3, 6, 8, 11, 12, 14, 16]
 else (bif Nat.ble i 3531 then .alpha [0, 1, 2] [3, 6, 8, 11, 12, 15, 16]
 else .alpha [0, 1, 2] [4, 7, 8, 9, 12, 14, 15]))
 else (bif Nat.ble i 3533 then .alpha [0, 1, 2] [4, 7, 8, 9, 12, 14, 16]
 else (bif Nat.ble i 3534 then .alpha [0, 1, 2] [3, 7, 8, 10, 11, 15, 16]
 else .alpha [0, 1, 2] [4, 7, 8, 10, 11, 15, 16]))))))

private def why1488 (i : Nat) : Reason :=
 (bif Nat.ble i 3559 then (bif Nat.ble i 3547 then (bif Nat.ble i 3541 then (bif Nat.ble i 3538 then (bif Nat.ble i 3536 then .alpha [0, 1, 2] [3, 7, 8, 10, 12, 15, 16]
 else (bif Nat.ble i 3537 then .alpha [0, 1, 2] [2, 7, 8, 11, 12, 13, 16]
 else .alpha [0, 1, 2] [4, 7, 8, 11, 12, 14, 15]))
 else (bif Nat.ble i 3539 then .alpha [0, 1, 2] [2, 7, 8, 11, 12, 15, 16]
 else (bif Nat.ble i 3540 then .alpha [0, 1, 2] [3, 7, 8, 11, 12, 15, 16]
 else .alpha [0, 1, 2] [4, 7, 8, 11, 12, 15, 16])))
 else (bif Nat.ble i 3544 then (bif Nat.ble i 3542 then .alpha [0, 1, 2] [6, 7, 10, 11, 12, 14, 15]
 else (bif Nat.ble i 3543 then .alpha [0, 1, 3] [0, 5, 6, 9, 11, 17, 18]
 else .alpha [0, 1, 3] [0, 5, 6, 9, 11, 17, 19]))
 else (bif Nat.ble i 3545 then .alpha [0, 1, 3] [0, 5, 6, 9, 11, 18, 19]
 else (bif Nat.ble i 3546 then .alpha [0, 1, 3] [1, 5, 6, 9, 12, 17, 18]
 else .alpha [0, 1, 3] [1, 5, 6, 9, 12, 17, 20]))))
 else (bif Nat.ble i 3553 then (bif Nat.ble i 3550 then (bif Nat.ble i 3548 then .alpha [0, 1, 3] [0, 5, 6, 10, 11, 17, 18]
 else (bif Nat.ble i 3549 then .alpha [0, 1, 3] [0, 5, 6, 10, 11, 18, 19]
 else .alpha [0, 1, 3] [1, 5, 6, 10, 12, 17, 18]))
 else (bif Nat.ble i 3551 then .alpha [0, 1, 3] [1, 5, 6, 10, 12, 17, 20]
 else (bif Nat.ble i 3552 then .alpha [0, 1, 3] [1, 5, 6, 10, 12, 18, 19]
 else .alpha [0, 1, 3] [0, 5, 7, 9, 10, 17, 18])))
 else (bif Nat.ble i 3556 then (bif Nat.ble i 3554 then .alpha [0, 1, 3] [0, 5, 7, 9, 10, 17, 19]
 else (bif Nat.ble i 3555 then .alpha [0, 1, 3] [0, 5, 7, 9, 10, 18, 19]
 else .alpha [0, 1, 3] [0, 5, 7, 9, 11, 17, 18]))
 else (bif Nat.ble i 3557 then .alpha [0, 1, 3] [0, 5, 7, 9, 11, 18, 19]
 else (bif Nat.ble i 3558 then .alpha [0, 1, 3] [4, 5, 7, 9, 11, 18, 19]
 else .alpha [0, 1, 3] [2, 5, 7, 9, 12, 17, 20])))))
 else (bif Nat.ble i 3571 then (bif Nat.ble i 3565 then (bif Nat.ble i 3562 then (bif Nat.ble i 3560 then .alpha [0, 1, 3] [2, 5, 7, 9, 12, 18, 19]
 else (bif Nat.ble i 3561 then .alpha [0, 1, 3] [2, 5, 7, 9, 12, 18, 20]
 else .alpha [0, 1, 3] [0, 5, 7, 10, 11, 18, 19]))
 else (bif Nat.ble i 3563 then .alpha [0, 1, 3] [2, 5, 7, 11, 12, 17, 20]
 else (bif Nat.ble i 3564 then .alpha [0, 1, 3] [2, 5, 7, 11, 12, 18, 20]
 else .alpha [0, 1, 3] [1, 5, 8, 9, 10, 17, 20])))
 else (bif Nat.ble i 3568 then (bif Nat.ble i 3566 then .alpha [0, 1, 3] [2, 5, 8, 9, 11, 17, 20]
 else (bif Nat.ble i 3567 then .alpha [0, 1, 3] [1, 5, 8, 9, 12, 17, 18]
 else .alpha [0, 1, 3] [3, 5, 8, 9, 12, 18, 19]))
 else (bif Nat.ble i 3569 then .alpha [0, 1, 3] [1, 5, 8, 9, 12, 19, 20]
 else (bif Nat.ble i 3570 then .alpha [0, 1, 3] [4, 5, 8, 10, 11, 18, 20]
 else .alpha [0, 1, 3] [4, 5, 8, 10, 11, 19, 20]))))
 else (bif Nat.ble i 3577 then (bif Nat.ble i 3574 then (bif Nat.ble i 3572 then .alpha [0, 1, 3] [1, 5, 8, 10, 12, 17, 18]
 else (bif Nat.ble i 3573 then .alpha [0, 1, 3] [1, 5, 8, 10, 12, 17, 20]
 else .alpha [0, 1, 3] [1, 5, 8, 10, 12, 18, 19]))
 else (bif Nat.ble i 3575 then .alpha [0, 1, 3] [1, 5, 8, 10, 12, 19, 20]
 else (bif Nat.ble i 3576 then .alpha [0, 1, 3] [2, 5, 8, 10, 12, 19, 20]
 else .alpha [0, 1, 3] [2, 5, 8, 11, 12, 17, 20])))
 else (bif Nat.ble i 3580 then (bif Nat.ble i 3578 then .alpha [0, 1, 3] [0, 6, 7, 9, 10, 17, 19]
 else (bif Nat.ble i 3579 then .alpha [0, 1, 3] [0, 6, 7, 9, 10, 18, 19]
 else .alpha [0, 1, 3] [0, 6, 7, 9, 11, 17, 18]))
 else (bif Nat.ble i 3581 then .alpha [0, 1, 3] [0, 6, 7, 9, 11, 18, 19]
 else (bif Nat.ble i 3582 then .alpha [0, 1, 3] [4, 6, 7, 9, 12, 17, 20]
 else .alpha [0, 1, 3] [3, 6, 7, 9, 12, 18, 19]))))))

private def why1536 (i : Nat) : Reason :=
 (bif Nat.ble i 3607 then (bif Nat.ble i 3595 then (bif Nat.ble i 3589 then (bif Nat.ble i 3586 then (bif Nat.ble i 3584 then .alpha [0, 1, 3] [3, 6, 7, 9, 12, 19, 20]
 else (bif Nat.ble i 3585 then .alpha [0, 1, 3] [4, 6, 7, 9, 12, 19, 20]
 else .alpha [0, 1, 3] [0, 6, 7, 10, 11, 17, 18]))
 else (bif Nat.ble i 3587 then .alpha [0, 1, 3] [0, 6, 7, 10, 11, 17, 19]
 else (bif Nat.ble i 3588 then .alpha [0, 1, 3] [3, 6, 7, 10, 11, 17, 20]
 else .alpha [0, 1, 3] [0, 6, 7, 10, 11, 18, 19])))
 else (bif Nat.ble i 3592 then (bif Nat.ble i 3590 then .alpha [0, 1, 3] [3, 6, 7, 10, 11, 18, 19]
 else (bif Nat.ble i 3591 then .alpha [0, 1, 3] [3, 6, 7, 10, 11, 18, 20]
 else .alpha [0, 1, 3] [4, 6, 7, 10, 11, 18, 20]))
 else (bif Nat.ble i 3593 then .alpha [0, 1, 3] [3, 6, 7, 10, 11, 19, 20]
 else (bif Nat.ble i 3594 then .alpha [0, 1, 3] [4, 6, 7, 10, 11, 19, 20]
 else .alpha [0, 1, 3] [3, 6, 7, 10, 12, 17, 20]))))
 else (bif Nat.ble i 3601 then (bif Nat.ble i 3598 then (bif Nat.ble i 3596 then .alpha [0, 1, 3] [4, 6, 7, 10, 12, 17, 20]
 else (bif Nat.ble i 3597 then .alpha [0, 1, 3] [3, 6, 7, 10, 12, 18, 20]
 else .alpha [0, 1, 3] [3, 6, 7, 10, 12, 19, 20]))
 else (bif Nat.ble i 3599 then .alpha [0, 1, 3] [3, 6, 7, 11, 12, 17, 20]
 else (bif Nat.ble i 3600 then .alpha [0, 1, 3] [3, 6, 7, 11, 12, 18, 20]
 else .alpha [0, 1, 3] [3, 6, 7, 11, 12, 19, 20])))
 else (bif Nat.ble i 3604 then (bif Nat.ble i 3602 then .alpha [0, 1, 3] [1, 6, 8, 9, 10, 17, 20]
 else (bif Nat.ble i 3603 then .alpha [0, 1, 3] [1, 6, 8, 9, 12, 17, 20]
 else .alpha [0, 1, 3] [1, 6, 8, 9, 12, 19, 20]))
 else (bif Nat.ble i 3605 then .alpha [0, 1, 3] [3, 6, 8, 10, 11, 18, 20]
 else (bif Nat.ble i 3606 then .alpha [0, 1, 3] [1, 6, 8, 10, 12, 17, 18]
 else .alpha [0, 1, 3] [1, 6, 8, 10, 12, 17, 19])))))
 else (bif Nat.ble i 3619 then (bif Nat.ble i 3613 then (bif Nat.ble i 3610 then (bif Nat.ble i 3608 then .alpha [0, 1, 3] [1, 6, 8, 10, 12, 17, 20]
 else (bif Nat.ble i 3609 then .alpha [0, 1, 3] [3, 6, 8, 10, 12, 18, 19]
 else .alpha [0, 1, 3] [3, 6, 8, 10, 12, 18, 20]))
 else (bif Nat.ble i 3611 then .alpha [0, 1, 3] [1, 6, 8, 10, 12, 19, 20]
 else (bif Nat.ble i 3612 then .alpha [0, 1, 3] [3, 6, 8, 10, 12, 19, 20]
 else .alpha [0, 1, 3] [3, 6, 8, 11, 12, 18, 20])))
 else (bif Nat.ble i 3616 then (bif Nat.ble i 3614 then .alpha [0, 1, 3] [3, 6, 8, 11, 12, 19, 20]
 else (bif Nat.ble i 3615 then .alpha [0, 1, 3] [4, 6, 8, 11, 12, 19, 20]
 else .alpha [0, 1, 3] [2, 7, 8, 9, 11, 17, 19]))
 else (bif Nat.ble i 3617 then .alpha [0, 1, 3] [2, 7, 8, 9, 11, 17, 20]
 else (bif Nat.ble i 3618 then .alpha [0, 1, 3] [2, 7, 8, 9, 12, 19, 20]
 else .alpha [0, 1, 3] [4, 7, 8, 10, 11, 18, 20]))))
 else (bif Nat.ble i 3625 then (bif Nat.ble i 3622 then (bif Nat.ble i 3620 then .alpha [0, 1, 3] [3, 7, 8, 10, 12, 19, 20]
 else (bif Nat.ble i 3621 then .alpha [0, 1, 3] [4, 7, 8, 10, 12, 19, 20]
 else .alpha [0, 1, 3] [4, 7, 8, 11, 12, 18, 19]))
 else (bif Nat.ble i 3623 then .alpha [0, 1, 3] [2, 7, 8, 11, 12, 18, 20]
 else (bif Nat.ble i 3624 then .alpha [0, 1, 3] [3, 7, 8, 11, 12, 18, 20]
 else .alpha [0, 1, 3] [4, 7, 8, 11, 12, 18, 20])))
 else (bif Nat.ble i 3628 then (bif Nat.ble i 3626 then .alpha [0, 1, 3] [2, 7, 8, 11, 12, 19, 20]
 else (bif Nat.ble i 3627 then .alpha [0, 1, 3] [3, 7, 8, 11, 12, 19, 20]
 else .alpha [0, 1, 3] [4, 7, 8, 11, 12, 19, 20]))
 else (bif Nat.ble i 3629 then .alpha [0, 1, 3] [5, 6, 9, 11, 17, 18, 20]
 else (bif Nat.ble i 3630 then .alpha [0, 1, 3] [5, 6, 10, 11, 17, 18, 20]
 else .alpha [0, 1, 3] [6, 7, 10, 11, 18, 19, 20]))))))

private def why1584 (i : Nat) : Reason :=
 (bif Nat.ble i 3655 then (bif Nat.ble i 3643 then (bif Nat.ble i 3637 then (bif Nat.ble i 3634 then (bif Nat.ble i 3632 then .alpha [0, 1, 3] [6, 8, 10, 12, 17, 19, 20]
 else (bif Nat.ble i 3633 then .alpha [0, 1, 4] [0, 5, 6, 9, 10, 21, 23]
 else .alpha [0, 1, 4] [0, 5, 6, 9, 11, 21, 22]))
 else (bif Nat.ble i 3635 then .alpha [0, 1, 4] [0, 5, 6, 9, 11, 22, 23]
 else (bif Nat.ble i 3636 then .alpha [0, 1, 4] [1, 5, 6, 9, 12, 21, 23]
 else .alpha [0, 1, 4] [1, 5, 6, 9, 12, 21, 24])))
 else (bif Nat.ble i 3640 then (bif Nat.ble i 3638 then .alpha [0, 1, 4] [0, 5, 6, 10, 11, 21, 22]
 else (bif Nat.ble i 3639 then .alpha [0, 1, 4] [1, 5, 6, 10, 12, 21, 23]
 else .alpha [0, 1, 4] [1, 5, 6, 10, 12, 21, 24]))
 else (bif Nat.ble i 3641 then .alpha [0, 1, 4] [1, 5, 6, 10, 12, 23, 24]
 else (bif Nat.ble i 3642 then .alpha [0, 1, 4] [0, 5, 7, 9, 10, 21, 22]
 else .alpha [0, 1, 4] [0, 5, 7, 9, 11, 21, 22]))))
 else (bif Nat.ble i 3649 then (bif Nat.ble i 3646 then (bif Nat.ble i 3644 then .alpha [0, 1, 4] [2, 5, 7, 9, 12, 21, 24]
 else (bif Nat.ble i 3645 then .alpha [0, 1, 4] [2, 5, 7, 9, 12, 22, 23]
 else .alpha [0, 1, 4] [2, 5, 7, 9, 12, 22, 24]))
 else (bif Nat.ble i 3647 then .alpha [0, 1, 4] [0, 5, 7, 10, 11, 21, 22]
 else (bif Nat.ble i 3648 then .alpha [0, 1, 4] [2, 5, 7, 11, 12, 21, 24]
 else .alpha [0, 1, 4] [2, 5, 8, 9, 11, 21, 24])))
 else (bif Nat.ble i 3652 then (bif Nat.ble i 3650 then .alpha [0, 1, 4] [2, 5, 8, 9, 11, 22, 23]
 else (bif Nat.ble i 3651 then .alpha [0, 1, 4] [2, 5, 8, 9, 11, 22, 24]
 else .alpha [0, 1, 4] [1, 5, 8, 9, 12, 23, 24]))
 else (bif Nat.ble i 3653 then .alpha [0, 1, 4] [2, 5, 8, 9, 12, 23, 24]
 else (bif Nat.ble i 3654 then .alpha [0, 1, 4] [1, 5, 8, 10, 12, 21, 23]
 else .alpha [0, 1, 4] [2, 5, 8, 10, 12, 21, 24])))))
 else (bif Nat.ble i 3667 then (bif Nat.ble i 3661 then (bif Nat.ble i 3658 then (bif Nat.ble i 3656 then .alpha [0, 1, 4] [1, 5, 8, 10, 12, 22, 23]
 else (bif Nat.ble i 3657 then .alpha [0, 1, 4] [1, 5, 8, 10, 12, 23, 24]
 else .alpha [0, 1, 4] [2, 5, 8, 11, 12, 23, 24]))
 else (bif Nat.ble i 3659 then .alpha [0, 1, 4] [0, 6, 7, 10, 11, 21, 22]
 else (bif Nat.ble i 3660 then .alpha [0, 1, 4] [3, 6, 7, 10, 11, 22, 24]
 else .alpha [0, 1, 4] [3, 6, 7, 10, 12, 22, 23])))
 else (bif Nat.ble i 3664 then (bif Nat.ble i 3662 then .alpha [0, 1, 4] [3, 6, 7, 10, 12, 22, 24]
 else (bif Nat.ble i 3663 then .alpha [0, 1, 4] [3, 6, 7, 11, 12, 21, 24]
 else .alpha [0, 1, 4] [3, 6, 7, 11, 12, 22, 24]))
 else (bif Nat.ble i 3665 then .alpha [0, 1, 4] [1, 6, 8, 9, 10, 21, 24]
 else (bif Nat.ble i 3666 then .alpha [0, 1, 4] [1, 6, 8, 9, 12, 21, 24]
 else .alpha [0, 1, 4] [1, 6, 8, 9, 12, 22, 23]))))
 else (bif Nat.ble i 3673 then (bif Nat.ble i 3670 then (bif Nat.ble i 3668 then .alpha [0, 1, 4] [1, 6, 8, 9, 12, 23, 24]
 else (bif Nat.ble i 3669 then .alpha [0, 1, 4] [3, 6, 8, 10, 11, 22, 23]
 else .alpha [0, 1, 4] [3, 6, 8, 10, 11, 22, 24]))
 else (bif Nat.ble i 3671 then .alpha [0, 1, 4] [1, 6, 8, 10, 12, 23, 24]
 else (bif Nat.ble i 3672 then .alpha [0, 1, 4] [3, 6, 8, 11, 12, 22, 24]
 else .alpha [0, 1, 4] [2, 7, 8, 9, 11, 21, 23])))
 else (bif Nat.ble i 3676 then (bif Nat.ble i 3674 then .alpha [0, 1, 4] [2, 7, 8, 9, 11, 21, 24]
 else (bif Nat.ble i 3675 then .alpha [0, 1, 4] [2, 7, 8, 9, 12, 21, 24]
 else .alpha [0, 1, 4] [4, 7, 8, 10, 12, 23, 24]))
 else (bif Nat.ble i 3677 then .alpha [0, 1, 4] [4, 7, 8, 11, 12, 22, 23]
 else (bif Nat.ble i 3678 then .alpha [0, 1, 4] [4, 7, 8, 11, 12, 22, 24]
 else .alpha [0, 1, 4] [3, 7, 8, 11, 12, 23, 24]))))))

private def why1632 (i : Nat) : Reason :=
 (bif Nat.ble i 3703 then (bif Nat.ble i 3691 then (bif Nat.ble i 3685 then (bif Nat.ble i 3682 then (bif Nat.ble i 3680 then .alpha [0, 1, 4] [4, 7, 8, 11, 12, 23, 24]
 else (bif Nat.ble i 3681 then .alpha [0, 1, 4] [5, 6, 9, 11, 21, 22, 23]
 else .alpha [0, 1, 4] [5, 6, 10, 11, 21, 22, 24]))
 else (bif Nat.ble i 3683 then .alpha [0, 1, 5] [0, 5, 6, 9, 11, 25, 26]
 else (bif Nat.ble i 3684 then .alpha [0, 1, 5] [1, 5, 6, 9, 12, 25, 27]
 else .alpha [0, 1, 5] [1, 5, 6, 9, 12, 25, 28])))
 else (bif Nat.ble i 3688 then (bif Nat.ble i 3686 then .alpha [0, 1, 5] [0, 5, 6, 10, 11, 25, 26]
 else (bif Nat.ble i 3687 then .alpha [0, 1, 5] [1, 5, 6, 10, 12, 25, 27]
 else .alpha [0, 1, 5] [2, 5, 7, 9, 12, 25, 28]))
 else (bif Nat.ble i 3689 then .alpha [0, 1, 5] [1, 5, 8, 9, 10, 25, 27]
 else (bif Nat.ble i 3690 then .alpha [0, 1, 5] [3, 5, 8, 9, 12, 27, 28]
 else .alpha [0, 1, 5] [4, 5, 8, 10, 11, 25, 27]))))
 else (bif Nat.ble i 3697 then (bif Nat.ble i 3694 then (bif Nat.ble i 3692 then .alpha [0, 1, 5] [4, 5, 8, 10, 11, 27, 28]
 else (bif Nat.ble i 3693 then .alpha [0, 1, 5] [1, 5, 8, 10, 12, 25, 27]
 else .alpha [0, 1, 5] [1, 5, 8, 10, 12, 26, 27]))
 else (bif Nat.ble i 3695 then .alpha [0, 1, 5] [1, 5, 8, 10, 12, 27, 28]
 else (bif Nat.ble i 3696 then .alpha [0, 1, 5] [0, 6, 7, 10, 11, 25, 26]
 else .alpha [0, 1, 5] [0, 6, 7, 10, 11, 25, 27])))
 else (bif Nat.ble i 3700 then (bif Nat.ble i 3698 then .alpha [0, 1, 5] [3, 6, 7, 10, 11, 25, 27]
 else (bif Nat.ble i 3699 then .alpha [0, 1, 5] [4, 6, 7, 10, 11, 25, 28]
 else .alpha [0, 1, 5] [0, 6, 7, 10, 11, 26, 27]))
 else (bif Nat.ble i 3701 then .alpha [0, 1, 5] [4, 6, 7, 10, 11, 26, 27]
 else (bif Nat.ble i 3702 then .alpha [0, 1, 5] [3, 6, 7, 10, 11, 26, 28]
 else .alpha [0, 1, 5] [3, 6, 7, 10, 11, 27, 28])))))
 else (bif Nat.ble i 3715 then (bif Nat.ble i 3709 then (bif Nat.ble i 3706 then (bif Nat.ble i 3704 then .alpha [0, 1, 5] [4, 6, 7, 10, 11, 27, 28]
 else (bif Nat.ble i 3705 then .alpha [0, 1, 5] [3, 6, 7, 11, 12, 26, 27]
 else .alpha [0, 1, 5] [1, 6, 8, 9, 10, 25, 27]))
 else (bif Nat.ble i 3707 then .alpha [0, 1, 5] [1, 6, 8, 9, 10, 25, 28]
 else (bif Nat.ble i 3708 then .alpha [0, 1, 5] [3, 6, 8, 10, 11, 25, 28]
 else .alpha [0, 1, 5] [3, 6, 8, 10, 11, 27, 28])))
 else (bif Nat.ble i 3712 then (bif Nat.ble i 3710 then .alpha [0, 1, 5] [1, 6, 8, 10, 12, 27, 28]
 else (bif Nat.ble i 3711 then .alpha [0, 1, 5] [3, 6, 8, 11, 12, 27, 28]
 else .alpha [0, 1, 5] [2, 7, 8, 9, 11, 26, 28]))
 else (bif Nat.ble i 3713 then .alpha [0, 1, 5] [4, 7, 8, 11, 12, 25, 28]
 else (bif Nat.ble i 3714 then .alpha [0, 1, 5] [4, 7, 8, 11, 12, 27, 28]
 else .alpha [0, 2, 3] [0, 5, 6, 13, 14, 17, 18]))))
 else (bif Nat.ble i 3721 then (bif Nat.ble i 3718 then (bif Nat.ble i 3716 then .alpha [0, 2, 3] [0, 5, 6, 13, 15, 17, 18]
 else (bif Nat.ble i 3717 then .alpha [0, 2, 3] [0, 5, 6, 13, 15, 18, 19]
 else .alpha [0, 2, 3] [1, 5, 6, 13, 16, 17, 19]))
 else (bif Nat.ble i 3719 then .alpha [0, 2, 3] [1, 5, 6, 13, 16, 17, 20]
 else (bif Nat.ble i 3720 then .alpha [0, 2, 3] [1, 5, 6, 13, 16, 18, 19]
 else .alpha [0, 2, 3] [0, 5, 6, 14, 15, 17, 18])))
 else (bif Nat.ble i 3724 then (bif Nat.ble i 3722 then .alpha [0, 2, 3] [0, 5, 6, 14, 15, 17, 19]
 else (bif Nat.ble i 3723 then .alpha [0, 2, 3] [0, 5, 6, 14, 15, 18, 19]
 else .alpha [0, 2, 3] [1, 5, 6, 14, 16, 17, 20]))
 else (bif Nat.ble i 3725 then .alpha [0, 2, 3] [1, 5, 6, 14, 16, 18, 20]
 else (bif Nat.ble i 3726 then .alpha [0, 2, 3] [0, 5, 7, 13, 14, 17, 19]
 else .alpha [0, 2, 3] [0, 5, 7, 13, 14, 18, 19]))))))

private def why1680 (i : Nat) : Reason :=
 (bif Nat.ble i 3751 then (bif Nat.ble i 3739 then (bif Nat.ble i 3733 then (bif Nat.ble i 3730 then (bif Nat.ble i 3728 then .alpha [0, 2, 3] [0, 5, 7, 13, 15, 18, 19]
 else (bif Nat.ble i 3729 then .alpha [0, 2, 3] [2, 5, 7, 13, 16, 17, 20]
 else .alpha [0, 2, 3] [2, 5, 7, 13, 16, 18, 19]))
 else (bif Nat.ble i 3731 then .alpha [0, 2, 3] [2, 5, 7, 13, 16, 18, 20]
 else (bif Nat.ble i 3732 then .alpha [0, 2, 3] [0, 5, 7, 14, 15, 17, 18]
 else .alpha [0, 2, 3] [0, 5, 7, 14, 15, 17, 19])))
 else (bif Nat.ble i 3736 then (bif Nat.ble i 3734 then .alpha [0, 2, 3] [0, 5, 7, 14, 15, 18, 19]
 else (bif Nat.ble i 3735 then .alpha [0, 2, 3] [2, 5, 7, 15, 16, 17, 20]
 else .alpha [0, 2, 3] [2, 5, 7, 15, 16, 19, 20]))
 else (bif Nat.ble i 3737 then .alpha [0, 2, 3] [1, 5, 8, 13, 14, 17, 20]
 else (bif Nat.ble i 3738 then .alpha [0, 2, 3] [2, 5, 8, 13, 14, 17, 20]
 else .alpha [0, 2, 3] [1, 5, 8, 13, 16, 17, 18]))))
 else (bif Nat.ble i 3745 then (bif Nat.ble i 3742 then (bif Nat.ble i 3740 then .alpha [0, 2, 3] [2, 5, 8, 13, 16, 17, 18]
 else (bif Nat.ble i 3741 then .alpha [0, 2, 3] [1, 5, 8, 13, 16, 17, 19]
 else .alpha [0, 2, 3] [1, 5, 8, 13, 16, 17, 20]))
 else (bif Nat.ble i 3743 then .alpha [0, 2, 3] [1, 5, 8, 13, 16, 19, 20]
 else (bif Nat.ble i 3744 then .alpha [0, 2, 3] [2, 5, 8, 13, 16, 19, 20]
 else .alpha [0, 2, 3] [3, 5, 8, 14, 15, 18, 19])))
 else (bif Nat.ble i 3748 then (bif Nat.ble i 3746 then .alpha [0, 2, 3] [4, 5, 8, 14, 15, 18, 19]
 else (bif Nat.ble i 3747 then .alpha [0, 2, 3] [1, 5, 8, 14, 16, 17, 18]
 else .alpha [0, 2, 3] [2, 5, 8, 14, 16, 17, 20]))
 else (bif Nat.ble i 3749 then .alpha [0, 2, 3] [1, 5, 8, 14, 16, 19, 20]
 else (bif Nat.ble i 3750 then .alpha [0, 2, 3] [2, 5, 8, 14, 16, 19, 20]
 else .alpha [0, 2, 3] [4, 5, 8, 15, 16, 18, 20])))))
 else (bif Nat.ble i 3763 then (bif Nat.ble i 3757 then (bif Nat.ble i 3754 then (bif Nat.ble i 3752 then .alpha [0, 2, 3] [0, 6, 7, 13, 14, 17, 18]
 else (bif Nat.ble i 3753 then .alpha [0, 2, 3] [0, 6, 7, 13, 14, 18, 19]
 else .alpha [0, 2, 3] [0, 6, 7, 13, 15, 17, 18]))
 else (bif Nat.ble i 3755 then .alpha [0, 2, 3] [0, 6, 7, 13, 15, 17, 19]
 else (bif Nat.ble i 3756 then .alpha [0, 2, 3] [0, 6, 7, 13, 15, 18, 19]
 else .alpha [0, 2, 3] [3, 6, 7, 13, 16, 17, 20])))
 else (bif Nat.ble i 3760 then (bif Nat.ble i 3758 then .alpha [0, 2, 3] [4, 6, 7, 13, 16, 17, 20]
 else (bif Nat.ble i 3759 then .alpha [0, 2, 3] [0, 6, 7, 14, 15, 17, 18]
 else .alpha [0, 2, 3] [0, 6, 7, 14, 15, 17, 19]))
 else (bif Nat.ble i 3761 then .alpha [0, 2, 3] [0, 6, 7, 14, 15, 18, 19]
 else (bif Nat.ble i 3762 then .alpha [0, 2, 3] [3, 6, 7, 14, 15, 19, 20]
 else .alpha [0, 2, 3] [4, 6, 7, 14, 15, 19, 20]))))
 else (bif Nat.ble i 3769 then (bif Nat.ble i 3766 then (bif Nat.ble i 3764 then .alpha [0, 2, 3] [4, 6, 7, 14, 16, 17, 20]
 else (bif Nat.ble i 3765 then .alpha [0, 2, 3] [3, 6, 7, 14, 16, 18, 19]
 else .alpha [0, 2, 3] [4, 6, 7, 14, 16, 18, 19]))
 else (bif Nat.ble i 3767 then .alpha [0, 2, 3] [3, 6, 7, 14, 16, 18, 20]
 else (bif Nat.ble i 3768 then .alpha [0, 2, 3] [3, 6, 7, 14, 16, 19, 20]
 else .alpha [0, 2, 3] [3, 6, 7, 15, 16, 17, 20])))
 else (bif Nat.ble i 3772 then (bif Nat.ble i 3770 then .alpha [0, 2, 3] [3, 6, 7, 15, 16, 18, 20]
 else (bif Nat.ble i 3771 then .alpha [0, 2, 3] [3, 6, 7, 15, 16, 19, 20]
 else .alpha [0, 2, 3] [4, 6, 7, 15, 16, 19, 20]))
 else (bif Nat.ble i 3773 then .alpha [0, 2, 3] [3, 6, 8, 13, 15, 19, 20]
 else (bif Nat.ble i 3774 then .alpha [0, 2, 3] [1, 6, 8, 13, 16, 17, 18]
 else .alpha [0, 2, 3] [1, 6, 8, 13, 16, 19, 20]))))))

private def why1728 (i : Nat) : Reason :=
 (bif Nat.ble i 3799 then (bif Nat.ble i 3787 then (bif Nat.ble i 3781 then (bif Nat.ble i 3778 then (bif Nat.ble i 3776 then .alpha [0, 2, 3] [3, 6, 8, 14, 15, 18, 20]
 else (bif Nat.ble i 3777 then .alpha [0, 2, 3] [3, 6, 8, 14, 16, 17, 19]
 else .alpha [0, 2, 3] [1, 6, 8, 14, 16, 17, 20]))
 else (bif Nat.ble i 3779 then .alpha [0, 2, 3] [1, 6, 8, 14, 16, 18, 20]
 else (bif Nat.ble i 3780 then .alpha [0, 2, 3] [3, 6, 8, 14, 16, 18, 20]
 else .alpha [0, 2, 3] [3, 6, 8, 14, 16, 19, 20])))
 else (bif Nat.ble i 3784 then (bif Nat.ble i 3782 then .alpha [0, 2, 3] [3, 6, 8, 15, 16, 18, 20]
 else (bif Nat.ble i 3783 then .alpha [0, 2, 3] [3, 6, 8, 15, 16, 19, 20]
 else .alpha [0, 2, 3] [2, 7, 8, 13, 15, 17, 20]))
 else (bif Nat.ble i 3785 then .alpha [0, 2, 3] [2, 7, 8, 13, 16, 17, 19]
 else (bif Nat.ble i 3786 then .alpha [0, 2, 3] [4, 7, 8, 13, 16, 18, 19]
 else .alpha [0, 2, 3] [4, 7, 8, 13, 16, 18, 20]))))
 else (bif Nat.ble i 3793 then (bif Nat.ble i 3790 then (bif Nat.ble i 3788 then .alpha [0, 2, 3] [4, 7, 8, 14, 15, 17, 20]
 else (bif Nat.ble i 3789 then .alpha [0, 2, 3] [4, 7, 8, 14, 15, 18, 19]
 else .alpha [0, 2, 3] [4, 7, 8, 14, 15, 19, 20]))
 else (bif Nat.ble i 3791 then .alpha [0, 2, 3] [2, 7, 8, 14, 16, 18, 20]
 else (bif Nat.ble i 3792 then .alpha [0, 2, 3] [2, 7, 8, 15, 16, 17, 20]
 else .alpha [0, 2, 3] [3, 7, 8, 15, 16, 17, 20])))
 else (bif Nat.ble i 3796 then (bif Nat.ble i 3794 then .alpha [0, 2, 3] [4, 7, 8, 15, 16, 17, 20]
 else (bif Nat.ble i 3795 then .alpha [0, 2, 3] [4, 7, 8, 15, 16, 18, 19]
 else .alpha [0, 2, 3] [4, 7, 8, 15, 16, 18, 20]))
 else (bif Nat.ble i 3797 then .alpha [0, 2, 3] [2, 7, 8, 15, 16, 19, 20]
 else (bif Nat.ble i 3798 then .alpha [0, 2, 3] [3, 7, 8, 15, 16, 19, 20]
 else .alpha [0, 2, 3] [4, 7, 8, 15, 16, 19, 20])))))
 else (bif Nat.ble i 3811 then (bif Nat.ble i 3805 then (bif Nat.ble i 3802 then (bif Nat.ble i 3800 then .alpha [0, 2, 3] [6, 7, 13, 15, 16, 17, 20]
 else (bif Nat.ble i 3801 then .alpha [0, 2, 3] [5, 6, 14, 15, 17, 18, 20]
 else .alpha [0, 2, 3] [5, 6, 14, 16, 17, 19, 20]))
 else (bif Nat.ble i 3803 then .alpha [0, 2, 3] [5, 7, 15, 16, 17, 19, 20]
 else (bif Nat.ble i 3804 then .alpha [0, 2, 4] [0, 5, 6, 13, 14, 21, 22]
 else .alpha [0, 2, 4] [0, 5, 6, 13, 15, 21, 22])))
 else (bif Nat.ble i 3808 then (bif Nat.ble i 3806 then .alpha [0, 2, 4] [1, 5, 6, 13, 16, 21, 23]
 else (bif Nat.ble i 3807 then .alpha [0, 2, 4] [1, 5, 6, 13, 16, 21, 24]
 else .alpha [0, 2, 4] [1, 5, 6, 13, 16, 22, 23]))
 else (bif Nat.ble i 3809 then .alpha [0, 2, 4] [1, 5, 6, 13, 16, 23, 24]
 else (bif Nat.ble i 3810 then .alpha [0, 2, 4] [0, 5, 6, 14, 15, 21, 22]
 else .alpha [0, 2, 4] [1, 5, 6, 14, 16, 21, 23]))))
 else (bif Nat.ble i 3817 then (bif Nat.ble i 3814 then (bif Nat.ble i 3812 then .alpha [0, 2, 4] [1, 5, 6, 14, 16, 21, 24]
 else (bif Nat.ble i 3813 then .alpha [0, 2, 4] [1, 5, 6, 14, 16, 22, 23]
 else .alpha [0, 2, 4] [0, 5, 7, 13, 15, 21, 22]))
 else (bif Nat.ble i 3815 then .alpha [0, 2, 4] [0, 5, 7, 13, 15, 22, 23]
 else (bif Nat.ble i 3816 then .alpha [0, 2, 4] [2, 5, 7, 13, 16, 21, 23]
 else .alpha [0, 2, 4] [2, 5, 7, 13, 16, 22, 24])))
 else (bif Nat.ble i 3820 then (bif Nat.ble i 3818 then .alpha [0, 2, 4] [0, 5, 7, 14, 15, 21, 22]
 else (bif Nat.ble i 3819 then .alpha [0, 2, 4] [2, 5, 7, 14, 16, 21, 23]
 else .alpha [0, 2, 4] [2, 5, 7, 14, 16, 21, 24]))
 else (bif Nat.ble i 3821 then .alpha [0, 2, 4] [2, 5, 7, 14, 16, 22, 24]
 else (bif Nat.ble i 3822 then .alpha [0, 2, 4] [2, 5, 7, 15, 16, 21, 24]
 else .alpha [0, 2, 4] [2, 5, 7, 15, 16, 22, 23]))))))

private def why1776 (i : Nat) : Reason :=
 (bif Nat.ble i 3847 then (bif Nat.ble i 3835 then (bif Nat.ble i 3829 then (bif Nat.ble i 3826 then (bif Nat.ble i 3824 then .alpha [0, 2, 4] [1, 5, 8, 13, 14, 21, 23]
 else (bif Nat.ble i 3825 then .alpha [0, 2, 4] [2, 5, 8, 13, 14, 21, 24]
 else .alpha [0, 2, 4] [2, 5, 8, 13, 14, 22, 23]))
 else (bif Nat.ble i 3827 then .alpha [0, 2, 4] [1, 5, 8, 13, 16, 21, 24]
 else (bif Nat.ble i 3828 then .alpha [0, 2, 4] [1, 5, 8, 13, 16, 22, 23]
 else .alpha [0, 2, 4] [1, 5, 8, 13, 16, 23, 24])))
 else (bif Nat.ble i 3832 then (bif Nat.ble i 3830 then .alpha [0, 2, 4] [2, 5, 8, 13, 16, 23, 24]
 else (bif Nat.ble i 3831 then .alpha [0, 2, 4] [1, 5, 8, 14, 16, 21, 22]
 else .alpha [0, 2, 4] [2, 5, 8, 14, 16, 22, 23]))
 else (bif Nat.ble i 3833 then .alpha [0, 2, 4] [2, 5, 8, 14, 16, 23, 24]
 else (bif Nat.ble i 3834 then .alpha [0, 2, 4] [0, 6, 7, 14, 15, 21, 22]
 else .alpha [0, 2, 4] [3, 6, 7, 14, 16, 22, 24]))))
 else (bif Nat.ble i 3841 then (bif Nat.ble i 3838 then (bif Nat.ble i 3836 then .alpha [0, 2, 4] [3, 6, 7, 14, 16, 23, 24]
 else (bif Nat.ble i 3837 then .alpha [0, 2, 4] [3, 6, 7, 15, 16, 21, 23]
 else .alpha [0, 2, 4] [3, 6, 7, 15, 16, 21, 24]))
 else (bif Nat.ble i 3839 then .alpha [0, 2, 4] [4, 6, 7, 15, 16, 21, 24]
 else (bif Nat.ble i 3840 then .alpha [0, 2, 4] [4, 6, 7, 15, 16, 22, 23]
 else .alpha [0, 2, 4] [3, 6, 7, 15, 16, 22, 24])))
 else (bif Nat.ble i 3844 then (bif Nat.ble i 3842 then .alpha [0, 2, 4] [3, 6, 8, 13, 15, 22, 24]
 else (bif Nat.ble i 3843 then .alpha [0, 2, 4] [1, 6, 8, 13, 16, 22, 23]
 else .alpha [0, 2, 4] [1, 6, 8, 13, 16, 23, 24]))
 else (bif Nat.ble i 3845 then .alpha [0, 2, 4] [3, 6, 8, 14, 15, 22, 24]
 else (bif Nat.ble i 3846 then .alpha [0, 2, 4] [1, 6, 8, 14, 16, 21, 24]
 else .alpha [0, 2, 4] [3, 6, 8, 14, 16, 22, 23])))))
 else (bif Nat.ble i 3859 then (bif Nat.ble i 3853 then (bif Nat.ble i 3850 then (bif Nat.ble i 3848 then .alpha [0, 2, 4] [3, 6, 8, 14, 16, 23, 24]
 else (bif Nat.ble i 3849 then .alpha [0, 2, 4] [3, 6, 8, 15, 16, 22, 24]
 else .alpha [0, 2, 4] [3, 6, 8, 15, 16, 23, 24]))
 else (bif Nat.ble i 3851 then .alpha [0, 2, 4] [2, 7, 8, 13, 15, 22, 23]
 else (bif Nat.ble i 3852 then .alpha [0, 2, 4] [2, 7, 8, 13, 16, 22, 23]
 else .alpha [0, 2, 4] [4, 7, 8, 14, 15, 22, 24])))
 else (bif Nat.ble i 3856 then (bif Nat.ble i 3854 then .alpha [0, 2, 4] [4, 7, 8, 14, 16, 21, 24]
 else (bif Nat.ble i 3855 then .alpha [0, 2, 4] [2, 7, 8, 15, 16, 22, 23]
 else .alpha [0, 2, 4] [2, 7, 8, 15, 16, 23, 24]))
 else (bif Nat.ble i 3857 then .alpha [0, 2, 4] [4, 7, 8, 15, 16, 23, 24]
 else (bif Nat.ble i 3858 then .alpha [0, 2, 5] [0, 5, 6, 13, 15, 25, 26]
 else .alpha [0, 2, 5] [1, 5, 6, 13, 16, 26, 27]))))
 else (bif Nat.ble i 3865 then (bif Nat.ble i 3862 then (bif Nat.ble i 3860 then .alpha [0, 2, 5] [0, 5, 6, 14, 15, 25, 26]
 else (bif Nat.ble i 3861 then .alpha [0, 2, 5] [1, 5, 6, 14, 16, 25, 27]
 else .alpha [0, 2, 5] [1, 5, 6, 14, 16, 25, 28]))
 else (bif Nat.ble i 3863 then .alpha [0, 2, 5] [1, 5, 6, 14, 16, 26, 27]
 else (bif Nat.ble i 3864 then .alpha [0, 2, 5] [2, 5, 7, 13, 16, 25, 27]
 else .alpha [0, 2, 5] [2, 5, 7, 13, 16, 26, 27])))
 else (bif Nat.ble i 3868 then (bif Nat.ble i 3866 then .alpha [0, 2, 5] [0, 5, 7, 14, 15, 25, 26]
 else (bif Nat.ble i 3867 then .alpha [0, 2, 5] [4, 5, 7, 15, 16, 26, 27]
 else .alpha [0, 2, 5] [2, 5, 8, 13, 15, 25, 28]))
 else (bif Nat.ble i 3869 then .alpha [0, 2, 5] [0, 6, 7, 13, 14, 25, 26]
 else (bif Nat.ble i 3870 then .alpha [0, 2, 5] [0, 6, 7, 14, 15, 25, 26]
 else .alpha [0, 2, 5] [3, 6, 7, 14, 15, 25, 27]))))))

private def why1824 (i : Nat) : Reason :=
 (bif Nat.ble i 3895 then (bif Nat.ble i 3883 then (bif Nat.ble i 3877 then (bif Nat.ble i 3874 then (bif Nat.ble i 3872 then .alpha [0, 2, 5] [4, 6, 7, 14, 15, 25, 28]
 else (bif Nat.ble i 3873 then .alpha [0, 2, 5] [0, 6, 7, 14, 15, 26, 27]
 else .alpha [0, 2, 5] [4, 6, 7, 14, 15, 26, 27]))
 else (bif Nat.ble i 3875 then .alpha [0, 2, 5] [3, 6, 7, 14, 15, 26, 28]
 else (bif Nat.ble i 3876 then .alpha [0, 2, 5] [3, 6, 7, 14, 15, 27, 28]
 else .alpha [0, 2, 5] [4, 6, 7, 14, 15, 27, 28])))
 else (bif Nat.ble i 3880 then (bif Nat.ble i 3878 then .alpha [0, 2, 5] [3, 6, 7, 14, 16, 25, 27]
 else (bif Nat.ble i 3879 then .alpha [0, 2, 5] [3, 6, 7, 14, 16, 26, 28]
 else .alpha [0, 2, 5] [3, 6, 7, 15, 16, 25, 28]))
 else (bif Nat.ble i 3881 then .alpha [0, 2, 5] [3, 6, 7, 15, 16, 26, 28]
 else (bif Nat.ble i 3882 then .alpha [0, 2, 5] [4, 6, 7, 15, 16, 26, 28]
 else .alpha [0, 2, 5] [3, 6, 7, 15, 16, 27, 28]))))
 else (bif Nat.ble i 3889 then (bif Nat.ble i 3886 then (bif Nat.ble i 3884 then .alpha [0, 2, 5] [1, 6, 8, 13, 14, 25, 27]
 else (bif Nat.ble i 3885 then .alpha [0, 2, 5] [3, 6, 8, 14, 15, 26, 28]
 else .alpha [0, 2, 5] [3, 6, 8, 14, 16, 26, 28]))
 else (bif Nat.ble i 3887 then .alpha [0, 2, 5] [3, 6, 8, 14, 16, 27, 28]
 else (bif Nat.ble i 3888 then .alpha [0, 2, 5] [3, 6, 8, 15, 16, 27, 28]
 else .alpha [0, 2, 5] [3, 7, 8, 13, 16, 26, 28])))
 else (bif Nat.ble i 3892 then (bif Nat.ble i 3890 then .alpha [0, 2, 5] [4, 7, 8, 13, 16, 26, 28]
 else (bif Nat.ble i 3891 then .alpha [0, 2, 5] [3, 7, 8, 13, 16, 27, 28]
 else .alpha [0, 2, 5] [4, 7, 8, 14, 15, 26, 28]))
 else (bif Nat.ble i 3893 then .alpha [0, 2, 5] [4, 7, 8, 15, 16, 25, 28]
 else (bif Nat.ble i 3894 then .alpha [0, 2, 5] [4, 7, 8, 15, 16, 26, 27]
 else .alpha [0, 2, 5] [5, 7, 14, 15, 25, 26, 28])))))
 else (bif Nat.ble i 3907 then (bif Nat.ble i 3901 then (bif Nat.ble i 3898 then (bif Nat.ble i 3896 then .alpha [0, 3, 4] [0, 5, 6, 17, 18, 21, 22]
 else (bif Nat.ble i 3897 then .alpha [0, 3, 4] [1, 5, 6, 17, 18, 22, 23]
 else .alpha [0, 3, 4] [0, 5, 6, 17, 19, 21, 22]))
 else (bif Nat.ble i 3899 then .alpha [0, 3, 4] [1, 5, 6, 17, 19, 21, 23]
 else (bif Nat.ble i 3900 then .alpha [0, 3, 4] [1, 5, 6, 17, 19, 21, 24]
 else .alpha [0, 3, 4] [0, 5, 6, 17, 19, 22, 23])))
 else (bif Nat.ble i 3904 then (bif Nat.ble i 3902 then .alpha [0, 3, 4] [1, 5, 6, 17, 20, 21, 22]
 else (bif Nat.ble i 3903 then .alpha [0, 3, 4] [1, 5, 6, 17, 20, 21, 23]
 else .alpha [0, 3, 4] [1, 5, 6, 17, 20, 21, 24]))
 else (bif Nat.ble i 3905 then .alpha [0, 3, 4] [1, 5, 6, 17, 20, 22, 23]
 else (bif Nat.ble i 3906 then .alpha [0, 3, 4] [0, 5, 6, 18, 19, 21, 22]
 else .alpha [0, 3, 4] [0, 5, 6, 18, 19, 21, 23]))))
 else (bif Nat.ble i 3913 then (bif Nat.ble i 3910 then (bif Nat.ble i 3908 then .alpha [0, 3, 4] [1, 5, 6, 18, 19, 21, 24]
 else (bif Nat.ble i 3909 then .alpha [0, 3, 4] [1, 5, 6, 18, 19, 22, 23]
 else .alpha [0, 3, 4] [0, 5, 7, 17, 18, 21, 22]))
 else (bif Nat.ble i 3911 then .alpha [0, 3, 4] [2, 5, 7, 17, 19, 21, 23]
 else (bif Nat.ble i 3912 then .alpha [0, 3, 4] [2, 5, 7, 17, 19, 21, 24]
 else .alpha [0, 3, 4] [2, 5, 7, 17, 19, 22, 24])))
 else (bif Nat.ble i 3916 then (bif Nat.ble i 3914 then .alpha [0, 3, 4] [2, 5, 7, 17, 20, 21, 23]
 else (bif Nat.ble i 3915 then .alpha [0, 3, 4] [2, 5, 7, 17, 20, 22, 23]
 else .alpha [0, 3, 4] [2, 5, 7, 18, 19, 21, 24]))
 else (bif Nat.ble i 3917 then .alpha [0, 3, 4] [2, 5, 7, 18, 19, 22, 23]
 else (bif Nat.ble i 3918 then .alpha [0, 3, 4] [2, 5, 7, 18, 20, 21, 23]
 else .alpha [0, 3, 4] [2, 5, 7, 18, 20, 21, 24]))))))

private def why1872 (i : Nat) : Reason :=
 (bif Nat.ble i 3943 then (bif Nat.ble i 3931 then (bif Nat.ble i 3925 then (bif Nat.ble i 3922 then (bif Nat.ble i 3920 then .alpha [0, 3, 4] [2, 5, 7, 18, 20, 22, 23]
 else (bif Nat.ble i 3921 then .alpha [0, 3, 4] [2, 5, 7, 18, 20, 23, 24]
 else .alpha [0, 3, 4] [1, 5, 8, 17, 18, 21, 22]))
 else (bif Nat.ble i 3923 then .alpha [0, 3, 4] [1, 5, 8, 17, 18, 21, 23]
 else (bif Nat.ble i 3924 then .alpha [0, 3, 4] [1, 5, 8, 17, 18, 21, 24]
 else .alpha [0, 3, 4] [2, 5, 8, 17, 18, 22, 23])))
 else (bif Nat.ble i 3928 then (bif Nat.ble i 3926 then .alpha [0, 3, 4] [2, 5, 8, 17, 20, 22, 23]
 else (bif Nat.ble i 3927 then .alpha [0, 3, 4] [2, 5, 8, 18, 19, 21, 24]
 else .alpha [0, 3, 4] [1, 5, 8, 18, 20, 21, 22]))
 else (bif Nat.ble i 3929 then .alpha [0, 3, 4] [1, 5, 8, 19, 20, 21, 23]
 else (bif Nat.ble i 3930 then .alpha [0, 3, 4] [2, 5, 8, 19, 20, 22, 23]
 else .alpha [0, 3, 4] [1, 5, 8, 19, 20, 23, 24]))))
 else (bif Nat.ble i 3937 then (bif Nat.ble i 3934 then (bif Nat.ble i 3932 then .alpha [0, 3, 4] [2, 5, 8, 19, 20, 23, 24]
 else (bif Nat.ble i 3933 then .alpha [0, 3, 4] [0, 6, 7, 17, 18, 21, 22]
 else .alpha [0, 3, 4] [3, 6, 7, 17, 19, 22, 24]))
 else (bif Nat.ble i 3935 then .alpha [0, 3, 4] [3, 6, 7, 18, 20, 22, 24]
 else (bif Nat.ble i 3936 then .alpha [0, 3, 4] [3, 6, 7, 19, 20, 21, 24]
 else .alpha [0, 3, 4] [3, 6, 7, 19, 20, 22, 24])))
 else (bif Nat.ble i 3940 then (bif Nat.ble i 3938 then .alpha [0, 3, 4] [1, 6, 8, 17, 18, 23, 24]
 else (bif Nat.ble i 3939 then .alpha [0, 3, 4] [3, 6, 8, 18, 19, 23, 24]
 else .alpha [0, 3, 4] [3, 6, 8, 18, 20, 22, 24]))
 else (bif Nat.ble i 3941 then .alpha [0, 3, 4] [1, 6, 8, 19, 20, 22, 23]
 else (bif Nat.ble i 3942 then .alpha [0, 3, 4] [1, 6, 8, 19, 20, 23, 24]
 else .alpha [0, 3, 4] [3, 6, 8, 19, 20, 23, 24])))))
 else (bif Nat.ble i 3955 then (bif Nat.ble i 3949 then (bif Nat.ble i 3946 then (bif Nat.ble i 3944 then .alpha [0, 3, 4] [4, 7, 8, 18, 19, 22, 24]
 else (bif Nat.ble i 3945 then .alpha [0, 3, 4] [4, 7, 8, 19, 20, 22, 24]
 else .alpha [0, 3, 4] [2, 7, 8, 19, 20, 23, 24]))
 else (bif Nat.ble i 3947 then .alpha [0, 3, 4] [4, 7, 8, 19, 20, 23, 24]
 else (bif Nat.ble i 3948 then .alpha [0, 3, 4] [5, 6, 17, 18, 20, 21, 22]
 else .alpha [0, 3, 4] [5, 8, 19, 20, 21, 23, 24])))
 else (bif Nat.ble i 3952 then (bif Nat.ble i 3950 then .alpha [0, 3, 5] [0, 5, 6, 17, 18, 25, 26]
 else (bif Nat.ble i 3951 then .alpha [0, 3, 5] [1, 5, 6, 17, 19, 25, 27]
 else .alpha [0, 3, 5] [1, 5, 6, 17, 19, 25, 28]))
 else (bif Nat.ble i 3953 then .alpha [0, 3, 5] [1, 5, 6, 18, 20, 25, 27]
 else (bif Nat.ble i 3954 then .alpha [0, 3, 5] [1, 5, 6, 18, 20, 25, 28]
 else .alpha [0, 3, 5] [0, 5, 7, 17, 19, 25, 27]))))
 else (bif Nat.ble i 3961 then (bif Nat.ble i 3958 then (bif Nat.ble i 3956 then .alpha [0, 3, 5] [2, 5, 7, 17, 19, 25, 28]
 else (bif Nat.ble i 3957 then .alpha [0, 3, 5] [2, 5, 7, 17, 20, 26, 28]
 else .alpha [0, 3, 5] [4, 5, 8, 18, 20, 27, 28]))
 else (bif Nat.ble i 3959 then .alpha [0, 3, 5] [1, 5, 8, 19, 20, 25, 27]
 else (bif Nat.ble i 3960 then .alpha [0, 3, 5] [1, 5, 8, 19, 20, 27, 28]
 else .alpha [0, 3, 5] [2, 5, 8, 19, 20, 27, 28])))
 else (bif Nat.ble i 3964 then (bif Nat.ble i 3962 then .alpha [0, 3, 5] [0, 6, 7, 17, 18, 25, 26]
 else (bif Nat.ble i 3963 then .alpha [0, 3, 5] [0, 6, 7, 17, 18, 25, 27]
 else .alpha [0, 3, 5] [0, 6, 7, 17, 18, 26, 27]))
 else (bif Nat.ble i 3965 then .alpha [0, 3, 5] [0, 6, 7, 17, 19, 25, 26]
 else (bif Nat.ble i 3966 then .alpha [0, 3, 5] [0, 6, 7, 17, 19, 25, 27]
 else .alpha [0, 3, 5] [0, 6, 7, 17, 19, 26, 27]))))))

private def why1920 (i : Nat) : Reason :=
 (bif Nat.ble i 3991 then (bif Nat.ble i 3979 then (bif Nat.ble i 3973 then (bif Nat.ble i 3970 then (bif Nat.ble i 3968 then .alpha [0, 3, 5] [4, 6, 7, 17, 20, 26, 28]
 else (bif Nat.ble i 3969 then .alpha [0, 3, 5] [0, 6, 7, 18, 19, 25, 26]
 else .alpha [0, 3, 5] [3, 6, 7, 18, 19, 25, 27]))
 else (bif Nat.ble i 3971 then .alpha [0, 3, 5] [3, 6, 7, 18, 19, 25, 28]
 else (bif Nat.ble i 3972 then .alpha [0, 3, 5] [0, 6, 7, 18, 19, 26, 27]
 else .alpha [0, 3, 5] [4, 6, 7, 18, 19, 26, 27])))
 else (bif Nat.ble i 3976 then (bif Nat.ble i 3974 then .alpha [0, 3, 5] [3, 6, 7, 19, 20, 25, 27]
 else (bif Nat.ble i 3975 then .alpha [0, 3, 5] [4, 6, 7, 19, 20, 25, 28]
 else .alpha [0, 3, 5] [1, 6, 8, 17, 18, 25, 27]))
 else (bif Nat.ble i 3977 then .alpha [0, 3, 5] [3, 6, 8, 18, 19, 26, 28]
 else (bif Nat.ble i 3978 then .alpha [0, 3, 5] [3, 6, 8, 18, 20, 27, 28]
 else .alpha [0, 3, 5] [3, 6, 8, 19, 20, 26, 28]))))
 else (bif Nat.ble i 3985 then (bif Nat.ble i 3982 then (bif Nat.ble i 3980 then .alpha [0, 3, 5] [1, 6, 8, 19, 20, 27, 28]
 else (bif Nat.ble i 3981 then .alpha [0, 3, 5] [3, 6, 8, 19, 20, 27, 28]
 else .alpha [0, 3, 5] [2, 7, 8, 18, 19, 27, 28]))
 else (bif Nat.ble i 3983 then .alpha [0, 3, 5] [3, 7, 8, 18, 20, 26, 28]
 else (bif Nat.ble i 3984 then .alpha [0, 3, 5] [4, 7, 8, 18, 20, 27, 28]
 else .alpha [0, 3, 5] [3, 7, 8, 19, 20, 25, 28])))
 else (bif Nat.ble i 3988 then (bif Nat.ble i 3986 then .alpha [0, 3, 5] [2, 7, 8, 19, 20, 27, 28]
 else (bif Nat.ble i 3987 then .alpha [0, 3, 5] [3, 7, 8, 19, 20, 27, 28]
 else .alpha [0, 3, 5] [4, 7, 8, 19, 20, 27, 28]))
 else (bif Nat.ble i 3989 then .alpha [0, 3, 5] [5, 6, 17, 18, 19, 26, 27]
 else (bif Nat.ble i 3990 then .alpha [0, 4, 5] [1, 5, 6, 22, 23, 25, 27]
 else .alpha [0, 4, 5] [1, 5, 6, 22, 23, 25, 28])))))
 else (bif Nat.ble i 4003 then (bif Nat.ble i 3997 then (bif Nat.ble i 3994 then (bif Nat.ble i 3992 then .alpha [0, 4, 5] [2, 5, 7, 21, 23, 26, 27]
 else (bif Nat.ble i 3993 then .alpha [0, 4, 5] [2, 5, 7, 21, 23, 26, 28]
 else .alpha [0, 4, 5] [2, 5, 7, 21, 24, 26, 27]))
 else (bif Nat.ble i 3995 then .alpha [0, 4, 5] [1, 5, 8, 23, 24, 26, 27]
 else (bif Nat.ble i 3996 then .alpha [0, 4, 5] [1, 5, 8, 23, 24, 27, 28]
 else .alpha [0, 4, 5] [3, 6, 7, 22, 24, 26, 28])))
 else (bif Nat.ble i 4000 then (bif Nat.ble i 3998 then .alpha [0, 4, 5] [4, 6, 7, 22, 24, 26, 28]
 else (bif Nat.ble i 3999 then .alpha [0, 4, 5] [1, 6, 8, 23, 24, 26, 27]
 else .alpha [0, 4, 5] [3, 6, 8, 23, 24, 26, 28]))
 else (bif Nat.ble i 4001 then .alpha [0, 4, 5] [1, 6, 8, 23, 24, 27, 28]
 else (bif Nat.ble i 4002 then .alpha [0, 4, 5] [3, 6, 8, 23, 24, 27, 28]
 else .alpha [0, 4, 5] [4, 7, 8, 22, 23, 27, 28]))))
 else (bif Nat.ble i 4009 then (bif Nat.ble i 4006 then (bif Nat.ble i 4004 then .alpha [1, 2, 3] [0, 9, 10, 13, 15, 18, 19]
 else (bif Nat.ble i 4005 then .alpha [1, 2, 3] [1, 9, 10, 13, 16, 17, 20]
 else .alpha [1, 2, 3] [0, 9, 10, 14, 15, 17, 18]))
 else (bif Nat.ble i 4007 then .alpha [1, 2, 3] [0, 9, 10, 14, 15, 17, 19]
 else (bif Nat.ble i 4008 then .alpha [1, 2, 3] [1, 9, 10, 14, 16, 17, 20]
 else .alpha [1, 2, 3] [1, 9, 10, 14, 16, 18, 20])))
 else (bif Nat.ble i 4012 then (bif Nat.ble i 4010 then .alpha [1, 2, 3] [0, 9, 11, 13, 14, 17, 18]
 else (bif Nat.ble i 4011 then .alpha [1, 2, 3] [0, 9, 11, 13, 14, 18, 19]
 else .alpha [1, 2, 3] [0, 9, 11, 13, 15, 17, 18]))
 else (bif Nat.ble i 4013 then .alpha [1, 2, 3] [0, 9, 11, 13, 15, 18, 19]
 else (bif Nat.ble i 4014 then .alpha [1, 2, 3] [2, 9, 11, 13, 16, 18, 20]
 else .alpha [1, 2, 3] [0, 9, 11, 14, 15, 17, 18]))))))

private def why1968 (i : Nat) : Reason :=
 (bif Nat.ble i 4039 then (bif Nat.ble i 4027 then (bif Nat.ble i 4021 then (bif Nat.ble i 4018 then (bif Nat.ble i 4016 then .alpha [1, 2, 3] [3, 9, 11, 14, 15, 17, 20]
 else (bif Nat.ble i 4017 then .alpha [1, 2, 3] [0, 9, 11, 14, 15, 18, 19]
 else .alpha [1, 2, 3] [2, 9, 11, 14, 16, 17, 19]))
 else (bif Nat.ble i 4019 then .alpha [1, 2, 3] [2, 9, 11, 14, 16, 17, 20]
 else (bif Nat.ble i 4020 then .alpha [1, 2, 3] [2, 9, 11, 14, 16, 18, 20]
 else .alpha [1, 2, 3] [2, 9, 11, 14, 16, 19, 20])))
 else (bif Nat.ble i 4024 then (bif Nat.ble i 4022 then .alpha [1, 2, 3] [2, 9, 11, 15, 16, 17, 20]
 else (bif Nat.ble i 4023 then .alpha [1, 2, 3] [2, 9, 11, 15, 16, 19, 20]
 else .alpha [1, 2, 3] [1, 9, 12, 13, 14, 17, 19]))
 else (bif Nat.ble i 4025 then .alpha [1, 2, 3] [1, 9, 12, 13, 14, 17, 20]
 else (bif Nat.ble i 4026 then .alpha [1, 2, 3] [2, 9, 12, 13, 14, 18, 20]
 else .alpha [1, 2, 3] [2, 9, 12, 13, 14, 19, 20]))))
 else (bif Nat.ble i 4033 then (bif Nat.ble i 4030 then (bif Nat.ble i 4028 then .alpha [1, 2, 3] [2, 9, 12, 13, 15, 17, 20]
 else (bif Nat.ble i 4029 then .alpha [1, 2, 3] [1, 9, 12, 13, 16, 17, 18]
 else .alpha [1, 2, 3] [2, 9, 12, 13, 16, 17, 19]))
 else (bif Nat.ble i 4031 then .alpha [1, 2, 3] [1, 9, 12, 13, 16, 17, 20]
 else (bif Nat.ble i 4032 then .alpha [1, 2, 3] [3, 9, 12, 13, 16, 18, 20]
 else .alpha [1, 2, 3] [1, 9, 12, 13, 16, 19, 20])))
 else (bif Nat.ble i 4036 then (bif Nat.ble i 4034 then .alpha [1, 2, 3] [2, 9, 12, 13, 16, 19, 20]
 else (bif Nat.ble i 4035 then .alpha [1, 2, 3] [2, 9, 12, 14, 16, 17, 18]
 else .alpha [1, 2, 3] [1, 9, 12, 14, 16, 17, 20]))
 else (bif Nat.ble i 4037 then .alpha [1, 2, 3] [1, 9, 12, 14, 16, 19, 20]
 else (bif Nat.ble i 4038 then .alpha [1, 2, 3] [2, 9, 12, 14, 16, 19, 20]
 else .alpha [1, 2, 3] [3, 9, 12, 15, 16, 18, 20])))))
 else (bif Nat.ble i 4051 then (bif Nat.ble i 4045 then (bif Nat.ble i 4042 then (bif Nat.ble i 4040 then .alpha [1, 2, 3] [0, 10, 11, 13, 14, 17, 18]
 else (bif Nat.ble i 4041 then .alpha [1, 2, 3] [0, 10, 11, 13, 14, 17, 19]
 else .alpha [1, 2, 3] [0, 10, 11, 13, 14, 18, 19]))
 else (bif Nat.ble i 4043 then .alpha [1, 2, 3] [0, 10, 11, 13, 15, 17, 18]
 else (bif Nat.ble i 4044 then .alpha [1, 2, 3] [0, 10, 11, 13, 15, 17, 19]
 else .alpha [1, 2, 3] [0, 10, 11, 13, 15, 18, 19])))
 else (bif Nat.ble i 4048 then (bif Nat.ble i 4046 then .alpha [1, 2, 3] [4, 10, 11, 13, 16, 19, 20]
 else (bif Nat.ble i 4047 then .alpha [1, 2, 3] [0, 10, 11, 14, 15, 17, 18]
 else .alpha [1, 2, 3] [0, 10, 11, 14, 15, 17, 19]))
 else (bif Nat.ble i 4049 then .alpha [1, 2, 3] [4, 10, 11, 14, 15, 17, 20]
 else (bif Nat.ble i 4050 then .alpha [1, 2, 3] [0, 10, 11, 14, 15, 18, 19]
 else .alpha [1, 2, 3] [4, 10, 11, 14, 15, 18, 19]))))
 else (bif Nat.ble i 4057 then (bif Nat.ble i 4054 then (bif Nat.ble i 4052 then .alpha [1, 2, 3] [3, 10, 11, 14, 15, 18, 20]
 else (bif Nat.ble i 4053 then .alpha [1, 2, 3] [3, 10, 11, 14, 15, 19, 20]
 else .alpha [1, 2, 3] [3, 10, 11, 14, 16, 19, 20]))
 else (bif Nat.ble i 4055 then .alpha [1, 2, 3] [4, 10, 11, 14, 16, 19, 20]
 else (bif Nat.ble i 4056 then .alpha [1, 2, 3] [3, 10, 11, 15, 16, 17, 19]
 else .alpha [1, 2, 3] [3, 10, 11, 15, 16, 17, 20])))
 else (bif Nat.ble i 4060 then (bif Nat.ble i 4058 then .alpha [1, 2, 3] [4, 10, 11, 15, 16, 17, 20]
 else (bif Nat.ble i 4059 then .alpha [1, 2, 3] [4, 10, 11, 15, 16, 18, 19]
 else .alpha [1, 2, 3] [3, 10, 11, 15, 16, 18, 20]))
 else (bif Nat.ble i 4061 then .alpha [1, 2, 3] [4, 10, 11, 15, 16, 18, 20]
 else (bif Nat.ble i 4062 then .alpha [1, 2, 3] [3, 10, 11, 15, 16, 19, 20]
 else .alpha [1, 2, 3] [1, 10, 12, 13, 14, 17, 20]))))))

private def why2016 (i : Nat) : Reason :=
 (bif Nat.ble i 4079 then (bif Nat.ble i 4071 then (bif Nat.ble i 4067 then (bif Nat.ble i 4065 then (bif Nat.ble i 4064 then .alpha [1, 2, 3] [1, 10, 12, 13, 16, 17, 18]
 else .alpha [1, 2, 3] [1, 10, 12, 13, 16, 17, 20])
 else (bif Nat.ble i 4066 then .alpha [1, 2, 3] [1, 10, 12, 13, 16, 18, 19]
 else .alpha [1, 2, 3] [1, 10, 12, 13, 16, 19, 20]))
 else (bif Nat.ble i 4069 then (bif Nat.ble i 4068 then .alpha [1, 2, 3] [2, 10, 12, 13, 16, 19, 20]
 else .alpha [1, 2, 3] [3, 10, 12, 14, 15, 18, 20])
 else (bif Nat.ble i 4070 then .alpha [1, 2, 3] [3, 10, 12, 14, 15, 19, 20]
 else .alpha [1, 2, 3] [1, 10, 12, 14, 16, 17, 18])))
 else (bif Nat.ble i 4075 then (bif Nat.ble i 4073 then (bif Nat.ble i 4072 then .alpha [1, 2, 3] [3, 10, 12, 14, 16, 17, 19]
 else .alpha [1, 2, 3] [1, 10, 12, 14, 16, 17, 20])
 else (bif Nat.ble i 4074 then .alpha [1, 2, 3] [3, 10, 12, 14, 16, 17, 20]
 else .alpha [1, 2, 3] [3, 10, 12, 14, 16, 18, 19]))
 else (bif Nat.ble i 4077 then (bif Nat.ble i 4076 then .alpha [1, 2, 3] [1, 10, 12, 14, 16, 18, 20]
 else .alpha [1, 2, 3] [1, 10, 12, 14, 16, 19, 20])
 else (bif Nat.ble i 4078 then .alpha [1, 2, 3] [3, 10, 12, 14, 16, 19, 20]
 else .alpha [1, 2, 3] [3, 10, 12, 15, 16, 17, 19]))))
 else (bif Nat.ble i 4087 then (bif Nat.ble i 4083 then (bif Nat.ble i 4081 then (bif Nat.ble i 4080 then .alpha [1, 2, 3] [3, 10, 12, 15, 16, 18, 20]
 else .alpha [1, 2, 3] [3, 10, 12, 15, 16, 19, 20])
 else (bif Nat.ble i 4082 then .alpha [1, 2, 3] [2, 11, 12, 13, 16, 18, 20]
 else .alpha [1, 2, 3] [2, 11, 12, 13, 16, 19, 20]))
 else (bif Nat.ble i 4085 then (bif Nat.ble i 4084 then .alpha [1, 2, 3] [4, 11, 12, 14, 15, 18, 19]
 else .alpha [1, 2, 3] [3, 11, 12, 14, 15, 19, 20])
 else (bif Nat.ble i 4086 then .alpha [1, 2, 3] [4, 11, 12, 14, 16, 17, 20]
 else .alpha [1, 2, 3] [3, 11, 12, 14, 16, 19, 20])))
 else (bif Nat.ble i 4091 then (bif Nat.ble i 4089 then (bif Nat.ble i 4088 then .alpha [1, 2, 3] [4, 11, 12, 14, 16, 19, 20]
 else .alpha [1, 2, 3] [3, 11, 12, 15, 16, 17, 20])
 else (bif Nat.ble i 4090 then .alpha [1, 2, 3] [3, 11, 12, 15, 16, 18, 19]
 else .alpha [1, 2, 3] [4, 11, 12, 15, 16, 18, 19]))
 else (bif Nat.ble i 4093 then (bif Nat.ble i 4092 then .alpha [1, 2, 3] [4, 11, 12, 15, 16, 18, 20]
 else .alpha [1, 2, 3] [3, 11, 12, 15, 16, 19, 20])
 else (bif Nat.ble i 4094 then .alpha [1, 2, 3] [9, 11, 12, 13, 15, 18, 20]
 else .alpha [1, 2, 3] [9, 11, 13, 15, 16, 18, 20])))))

private def why (i : Nat) : Reason :=
 (bif Nat.ble i 3055 then (bif Nat.ble i 2527 then (bif Nat.ble i 2287 then (bif Nat.ble i 2143 then (bif Nat.ble i 2095 then why0 i
 else why48 i)
 else (bif Nat.ble i 2191 then why96 i
 else (bif Nat.ble i 2239 then why144 i
 else why192 i)))
 else (bif Nat.ble i 2383 then (bif Nat.ble i 2335 then why240 i
 else why288 i)
 else (bif Nat.ble i 2431 then why336 i
 else (bif Nat.ble i 2479 then why384 i
 else why432 i))))
 else (bif Nat.ble i 2767 then (bif Nat.ble i 2623 then (bif Nat.ble i 2575 then why480 i
 else why528 i)
 else (bif Nat.ble i 2671 then why576 i
 else (bif Nat.ble i 2719 then why624 i
 else why672 i)))
 else (bif Nat.ble i 2911 then (bif Nat.ble i 2815 then why720 i
 else (bif Nat.ble i 2863 then why768 i
 else why816 i))
 else (bif Nat.ble i 2959 then why864 i
 else (bif Nat.ble i 3007 then why912 i
 else why960 i)))))
 else (bif Nat.ble i 3583 then (bif Nat.ble i 3295 then (bif Nat.ble i 3151 then (bif Nat.ble i 3103 then why1008 i
 else why1056 i)
 else (bif Nat.ble i 3199 then why1104 i
 else (bif Nat.ble i 3247 then why1152 i
 else why1200 i)))
 else (bif Nat.ble i 3439 then (bif Nat.ble i 3343 then why1248 i
 else (bif Nat.ble i 3391 then why1296 i
 else why1344 i))
 else (bif Nat.ble i 3487 then why1392 i
 else (bif Nat.ble i 3535 then why1440 i
 else why1488 i))))
 else (bif Nat.ble i 3823 then (bif Nat.ble i 3679 then (bif Nat.ble i 3631 then why1536 i
 else why1584 i)
 else (bif Nat.ble i 3727 then why1632 i
 else (bif Nat.ble i 3775 then why1680 i
 else why1728 i)))
 else (bif Nat.ble i 3967 then (bif Nat.ble i 3871 then why1776 i
 else (bif Nat.ble i 3919 then why1824 i
 else why1872 i))
 else (bif Nat.ble i 4015 then why1920 i
 else (bif Nat.ble i 4063 then why1968 i
 else why2016 i))))))

private def step (i : Nat) : Bool := legal (fact i) (why i)
private theorem stepOk2048 : interval step 2048 2080 = true := by decide +kernel
private theorem stepOk2080 : interval step 2080 2112 = true := by decide +kernel
private theorem stepOk2112 : interval step 2112 2144 = true := by decide +kernel
private theorem stepOk2144 : interval step 2144 2176 = true := by decide +kernel
private theorem stepOk2176 : interval step 2176 2208 = true := by decide +kernel
private theorem stepOk2208 : interval step 2208 2240 = true := by decide +kernel
private theorem stepOk2240 : interval step 2240 2272 = true := by decide +kernel
private theorem stepOk2272 : interval step 2272 2304 = true := by decide +kernel
private theorem stepOk2304 : interval step 2304 2336 = true := by decide +kernel
private theorem stepOk2336 : interval step 2336 2368 = true := by decide +kernel
private theorem stepOk2368 : interval step 2368 2400 = true := by decide +kernel
private theorem stepOk2400 : interval step 2400 2432 = true := by decide +kernel
private theorem stepOk2432 : interval step 2432 2464 = true := by decide +kernel
private theorem stepOk2464 : interval step 2464 2496 = true := by decide +kernel
private theorem stepOk2496 : interval step 2496 2528 = true := by decide +kernel
private theorem stepOk2528 : interval step 2528 2560 = true := by decide +kernel
private theorem stepOk2560 : interval step 2560 2592 = true := by decide +kernel
private theorem stepOk2592 : interval step 2592 2624 = true := by decide +kernel
private theorem stepOk2624 : interval step 2624 2656 = true := by decide +kernel
private theorem stepOk2656 : interval step 2656 2688 = true := by decide +kernel
private theorem stepOk2688 : interval step 2688 2720 = true := by decide +kernel
private theorem stepOk2720 : interval step 2720 2752 = true := by decide +kernel
private theorem stepOk2752 : interval step 2752 2784 = true := by decide +kernel
private theorem stepOk2784 : interval step 2784 2816 = true := by decide +kernel
private theorem stepOk2816 : interval step 2816 2848 = true := by decide +kernel
private theorem stepOk2848 : interval step 2848 2880 = true := by decide +kernel
private theorem stepOk2880 : interval step 2880 2912 = true := by decide +kernel
private theorem stepOk2912 : interval step 2912 2944 = true := by decide +kernel
private theorem stepOk2944 : interval step 2944 2976 = true := by decide +kernel
private theorem stepOk2976 : interval step 2976 3008 = true := by decide +kernel
private theorem stepOk3008 : interval step 3008 3040 = true := by decide +kernel
private theorem stepOk3040 : interval step 3040 3072 = true := by decide +kernel
private theorem stepOk3072 : interval step 3072 3104 = true := by decide +kernel
private theorem stepOk3104 : interval step 3104 3136 = true := by decide +kernel
private theorem stepOk3136 : interval step 3136 3168 = true := by decide +kernel
private theorem stepOk3168 : interval step 3168 3200 = true := by decide +kernel
private theorem stepOk3200 : interval step 3200 3232 = true := by decide +kernel
private theorem stepOk3232 : interval step 3232 3264 = true := by decide +kernel
private theorem stepOk3264 : interval step 3264 3296 = true := by decide +kernel
private theorem stepOk3296 : interval step 3296 3328 = true := by decide +kernel
private theorem stepOk3328 : interval step 3328 3360 = true := by decide +kernel
private theorem stepOk3360 : interval step 3360 3392 = true := by decide +kernel
private theorem stepOk3392 : interval step 3392 3424 = true := by decide +kernel
private theorem stepOk3424 : interval step 3424 3456 = true := by decide +kernel
private theorem stepOk3456 : interval step 3456 3488 = true := by decide +kernel
private theorem stepOk3488 : interval step 3488 3520 = true := by decide +kernel
private theorem stepOk3520 : interval step 3520 3552 = true := by decide +kernel
private theorem stepOk3552 : interval step 3552 3584 = true := by decide +kernel
private theorem stepOk3584 : interval step 3584 3616 = true := by decide +kernel
private theorem stepOk3616 : interval step 3616 3648 = true := by decide +kernel
private theorem stepOk3648 : interval step 3648 3680 = true := by decide +kernel
private theorem stepOk3680 : interval step 3680 3712 = true := by decide +kernel
private theorem stepOk3712 : interval step 3712 3744 = true := by decide +kernel
private theorem stepOk3744 : interval step 3744 3776 = true := by decide +kernel
private theorem stepOk3776 : interval step 3776 3808 = true := by decide +kernel
private theorem stepOk3808 : interval step 3808 3840 = true := by decide +kernel
private theorem stepOk3840 : interval step 3840 3872 = true := by decide +kernel
private theorem stepOk3872 : interval step 3872 3904 = true := by decide +kernel
private theorem stepOk3904 : interval step 3904 3936 = true := by decide +kernel
private theorem stepOk3936 : interval step 3936 3968 = true := by decide +kernel
private theorem stepOk3968 : interval step 3968 4000 = true := by decide +kernel
private theorem stepOk4000 : interval step 4000 4032 = true := by decide +kernel
private theorem stepOk4032 : interval step 4032 4064 = true := by decide +kernel
private theorem stepOk4064 : interval step 4064 4096 = true := by decide +kernel
private theorem stepAll : interval step 2048 4096 = true :=
  (intervals (intervals (intervals (intervals (intervals (intervals stepOk2048 stepOk2080) (intervals stepOk2112 stepOk2144)) (intervals (intervals stepOk2176 stepOk2208) (intervals stepOk2240 stepOk2272))) (intervals (intervals (intervals stepOk2304 stepOk2336) (intervals stepOk2368 stepOk2400)) (intervals (intervals stepOk2432 stepOk2464) (intervals stepOk2496 stepOk2528)))) (intervals (intervals (intervals (intervals stepOk2560 stepOk2592) (intervals stepOk2624 stepOk2656)) (intervals (intervals stepOk2688 stepOk2720) (intervals stepOk2752 stepOk2784))) (intervals (intervals (intervals stepOk2816 stepOk2848) (intervals stepOk2880 stepOk2912)) (intervals (intervals stepOk2944 stepOk2976) (intervals stepOk3008 stepOk3040))))) (intervals (intervals (intervals (intervals (intervals stepOk3072 stepOk3104) (intervals stepOk3136 stepOk3168)) (intervals (intervals stepOk3200 stepOk3232) (intervals stepOk3264 stepOk3296))) (intervals (intervals (intervals stepOk3328 stepOk3360) (intervals stepOk3392 stepOk3424)) (intervals (intervals stepOk3456 stepOk3488) (intervals stepOk3520 stepOk3552)))) (intervals (intervals (intervals (intervals stepOk3584 stepOk3616) (intervals stepOk3648 stepOk3680)) (intervals (intervals stepOk3712 stepOk3744) (intervals stepOk3776 stepOk3808))) (intervals (intervals (intervals stepOk3840 stepOk3872) (intervals stepOk3904 stepOk3936)) (intervals (intervals stepOk3968 stepOk4000) (intervals stepOk4032 stepOk4064))))))

theorem valid {p : Nat → Bool} (d : Model p)
    (prior : ∀ i, i < 2048 → Holds (fun v => p v = true) (fact i)) :
    ∀ i, i < 4096 → Holds (fun v => p v = true) (fact i) := by
  intro i hi
  by_cases early : i < 2048
  · exact prior i early
  exact d.sound (List.all_eq_true.mp stepAll i (List.mem_range'_1.mpr (by omega)))

end Erdos151.Order67.Master.Priv.Six.Data.Input1
