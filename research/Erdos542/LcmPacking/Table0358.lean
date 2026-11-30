module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight358 (a : ℕ) : ℕ :=
  (if a ≤ 183 then
  (if a ≤ 91 then
    (if a ≤ 45 then
      0 else
      (if a ≤ 68 then
        0 else
        (if a ≤ 80 then
          (if a ≤ 74 then
            (if a ≤ 71 then 0 else (if a ≤ 73 then (if a ≤ 72 then 0 else 2284) else 0)) else
            (if a ≤ 77 then 0 else (if a ≤ 79 then (if a ≤ 78 then 0 else 2110) else 0))) else
          (if a ≤ 86 then
            (if a ≤ 83 then (if a ≤ 82 then 0 else 2009) else (if a ≤ 85 then 0 else 1717)) else
            (if a ≤ 89 then (if a ≤ 88 then 0 else 1873) else 0))))) else
    (if a ≤ 137 then
      (if a ≤ 114 then
        (if a ≤ 103 then
          (if a ≤ 97 then
            (if a ≤ 94 then (if a ≤ 93 then (if a ≤ 92 then 0 else 1793) else 1571) else (if a ≤ 96 then 0 else 1719)) else
            (if a ≤ 100 then 0 else (if a ≤ 102 then (if a ≤ 101 then 1651 else 0) else 1619))) else
          (if a ≤ 109 then
            (if a ≤ 106 then (if a ≤ 105 then 0 else 4089) else (if a ≤ 108 then (if a ≤ 107 then 1558 else 0) else 1530)) else
            (if a ≤ 112 then (if a ≤ 111 then (if a ≤ 110 then 0 else 1245) else 0) else (if a ≤ 113 then 1475 else 0)))) else
        (if a ≤ 126 then
          (if a ≤ 120 then
            (if a ≤ 117 then 0 else (if a ≤ 119 then (if a ≤ 118 then 3673 else 1378) else 0)) else
            (if a ≤ 123 then (if a ≤ 122 then (if a ≤ 121 then 4133 else 4099) else 0) else (if a ≤ 125 then (if a ≤ 124 then 4033 else 0) else 1985))) else
          (if a ≤ 132 then
            (if a ≤ 129 then (if a ≤ 128 then (if a ≤ 127 then 3938 else 3907) else 3655) else (if a ≤ 131 then (if a ≤ 130 then 0 else 3817) else 1894)) else
            (if a ≤ 135 then (if a ≤ 134 then (if a ≤ 133 then 3760 else 3732) else 1852) else (if a ≤ 136 then 3677 else 3650))))) else
      (if a ≤ 160 then
        (if a ≤ 149 then
          (if a ≤ 143 then
            (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 0 else 3598) else 0) else (if a ≤ 142 then (if a ≤ 141 then 0 else 3522) else 3497)) else
            (if a ≤ 146 then (if a ≤ 145 then (if a ≤ 144 then 0 else 5350) else 3425) else (if a ≤ 148 then (if a ≤ 147 then 1701 else 3379) else 3356))) else
          (if a ≤ 155 then
            (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 3889 else 3312) else 3290) else (if a ≤ 154 then (if a ≤ 153 then 0 else 2051) else 3226)) else
            (if a ≤ 158 then (if a ≤ 157 then (if a ≤ 156 then 0 else 3185) else 3165) else (if a ≤ 159 then 3145 else 3125)))) else
        (if a ≤ 172 then
          (if a ≤ 166 then
            (if a ≤ 163 then (if a ≤ 162 then (if a ≤ 161 then 3106 else 5145) else 3068) else (if a ≤ 165 then (if a ≤ 164 then 3049 else 0) else 3013)) else
            (if a ≤ 169 then (if a ≤ 168 then (if a ≤ 167 then 2995 else 1489) else 0) else (if a ≤ 171 then (if a ≤ 170 then 0 else 5364) else 2907))) else
          (if a ≤ 178 then
            (if a ≤ 175 then (if a ≤ 174 then (if a ≤ 173 then 2891 else 0) else 2858) else (if a ≤ 177 then (if a ≤ 176 then 0 else 2825) else 2809)) else
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 2794 else 5556) else 5525) else (if a ≤ 182 then 6140 else 5465))))))) else
  (if a ≤ 275 then
    (if a ≤ 229 then
      (if a ≤ 206 then
        (if a ≤ 195 then
          (if a ≤ 189 then
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 5377) else (if a ≤ 188 then (if a ≤ 187 then 5348 else 5320) else 5292)) else
            (if a ≤ 192 then (if a ≤ 191 then (if a ≤ 190 then 5264 else 5236) else 5209) else (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else 5129))) else
          (if a ≤ 201 then
            (if a ≤ 198 then (if a ≤ 197 then (if a ≤ 196 then 5103 else 5077) else 6735) else (if a ≤ 200 then (if a ≤ 199 then 5026 else 5000) else 4976)) else
            (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 4902) else (if a ≤ 205 then 4879 else 4855)))) else
        (if a ≤ 218 then
          (if a ≤ 212 then
            (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785) else (if a ≤ 211 then (if a ≤ 210 then 4819 else 4740) else 4717)) else
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 217 then (if a ≤ 216 then 6945 else 4609) else 4588))) else
          (if a ≤ 224 then
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 4546) else 4525) else (if a ≤ 223 then (if a ≤ 222 then 6757 else 4485) else 4465)) else
            (if a ≤ 227 then (if a ≤ 226 then (if a ≤ 225 then 4445 else 4425) else 4406) else (if a ≤ 228 then 7791 else 4367))))) else
      (if a ≤ 252 then
        (if a ≤ 241 then
          (if a ≤ 235 then
            (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 9560 else 4330) else 4311) else (if a ≤ 234 then (if a ≤ 233 then 4292 else 5699) else 4256)) else
            (if a ≤ 238 then (if a ≤ 237 then (if a ≤ 236 then 4238 else 4220) else 4202) else (if a ≤ 240 then (if a ≤ 239 then 4185 else 8334) else 4150))) else
          (if a ≤ 247 then
            (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 4133 else 4116) else 4099) else (if a ≤ 246 then (if a ≤ 245 then 5588 else 9931) else 4049)) else
            (if a ≤ 250 then (if a ≤ 249 then (if a ≤ 248 then 4033 else 4017) else 8000) else (if a ≤ 251 then 3985 else 5953)))) else
        (if a ≤ 264 then
          (if a ≤ 258 then
            (if a ≤ 255 then (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else 5346) else (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else 4098)) else
            (if a ≤ 261 then (if a ≤ 260 then (if a ≤ 259 then 3862 else 7693) else 3832) else (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 5682))) else
          (if a ≤ 270 then
            (if a ≤ 267 then (if a ≤ 266 then (if a ≤ 265 then 3774 else 3760) else 3746) else (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else 5556)) else
            (if a ≤ 273 then (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else 4850) else (if a ≤ 274 then 3650 else 4876)))))) else
    (if a ≤ 321 then
      (if a ≤ 298 then
        (if a ≤ 287 then
          (if a ≤ 281 then
            (if a ≤ 278 then (if a ≤ 277 then (if a ≤ 276 then 7247 else 3611) else 3598) else (if a ≤ 280 then (if a ≤ 279 then 3585 else 7636) else 3559)) else
            (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 7093 else 3534) else 3522) else (if a ≤ 286 then (if a ≤ 285 then 5264 else 3497) else 3485))) else
          (if a ≤ 293 then
            (if a ≤ 290 then (if a ≤ 289 then (if a ≤ 288 then 6945 else 3461) else 5269) else (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413)) else
            (if a ≤ 296 then (if a ≤ 295 then (if a ≤ 294 then 5103 else 3390) else 3379) else (if a ≤ 297 then 3368 else 3356)))) else
        (if a ≤ 310 then
          (if a ≤ 304 then
            (if a ≤ 301 then (if a ≤ 300 then (if a ≤ 299 then 3345 else 5000) else 3323) else (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else 3290)) else
            (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 6536) else 3258) else (if a ≤ 309 then (if a ≤ 308 then 6608 else 3237) else 3226))) else
          (if a ≤ 316 then
            (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 7123) else 3195) else (if a ≤ 315 then (if a ≤ 314 then 3185 else 4815) else 3165)) else
            (if a ≤ 319 then (if a ≤ 318 then (if a ≤ 317 then 3155 else 3145) else 3135) else (if a ≤ 320 then 3125 else 3116))))) else
      (if a ≤ 344 then
        (if a ≤ 333 then
          (if a ≤ 327 then
            (if a ≤ 324 then (if a ≤ 323 then (if a ≤ 322 then 3106 else 3096) else 3087) else (if a ≤ 326 then (if a ≤ 325 then 3077 else 3068) else 3059)) else
            (if a ≤ 330 then (if a ≤ 329 then (if a ≤ 328 then 3049 else 3040) else 8761) else (if a ≤ 332 then (if a ≤ 331 then 3022 else 3013) else 3004))) else
          (if a ≤ 339 then
            (if a ≤ 336 then (if a ≤ 335 then (if a ≤ 334 then 2995 else 2986) else 4465) else (if a ≤ 338 then (if a ≤ 337 then 2968 else 5918) else 2950)) else
            (if a ≤ 342 then (if a ≤ 341 then (if a ≤ 340 then 6420 else 2933) else 2924) else (if a ≤ 343 then 2916 else 2907)))) else
        (if a ≤ 356 then
          (if a ≤ 350 then
            (if a ≤ 347 then (if a ≤ 346 then (if a ≤ 345 then 2899 else 2891) else 2882) else (if a ≤ 349 then (if a ≤ 348 then 7663 else 2866) else 2858)) else
            (if a ≤ 353 then (if a ≤ 352 then (if a ≤ 351 then 2850 else 5682) else 2833) else (if a ≤ 355 then (if a ≤ 354 then 2825 else 2817) else 2809))) else
          (if a ≤ 362 then
            (if a ≤ 359 then (if a ≤ 358 then (if a ≤ 357 then 2825 else 2794) else 2786) else (if a ≤ 361 then (if a ≤ 360 then 2778 else 2771) else 2763)) else
            (if a ≤ 365 then (if a ≤ 364 then (if a ≤ 363 then 2755 else 2748) else 2740) else (if a ≤ 366 then 2733 else 2725))))))))
private theorem cert358 : BlockCertificate 358 367 1000000 weight358 := by decide +kernel
private theorem range358 : CheckedRange 358 367 := checked_range_of_weights weight358 cert358

private def weight368 (a : ℕ) : ℕ :=
  (if a ≤ 188 then
  (if a ≤ 94 then
    (if a ≤ 47 then
      (if a ≤ 23 then
        (if a ≤ 11 then
          0 else
          (if a ≤ 17 then
            0 else
            (if a ≤ 20 then 0 else (if a ≤ 22 then 0 else 3608)))) else
        (if a ≤ 35 then
          0 else
          (if a ≤ 41 then
            (if a ≤ 38 then (if a ≤ 37 then (if a ≤ 36 then 0 else 1245) else 0) else (if a ≤ 40 then 0 else 1801)) else
            0))) else
      (if a ≤ 71 then
        0 else
        (if a ≤ 83 then
          (if a ≤ 77 then
            (if a ≤ 74 then 0 else (if a ≤ 76 then (if a ≤ 75 then 0 else 147) else 0)) else
            (if a ≤ 80 then (if a ≤ 79 then (if a ≤ 78 then 713 else 2110) else 0) else (if a ≤ 82 then 0 else 2009))) else
          (if a ≤ 89 then
            (if a ≤ 86 then (if a ≤ 85 then 0 else 1717) else (if a ≤ 88 then (if a ≤ 87 then 5350 else 0) else 1873)) else
            (if a ≤ 92 then (if a ≤ 91 then 0 else 156) else (if a ≤ 93 then 1793 else 0)))))) else
    (if a ≤ 141 then
      (if a ≤ 118 then
        (if a ≤ 106 then
          (if a ≤ 100 then
            (if a ≤ 97 then (if a ≤ 96 then 0 else 1719) else (if a ≤ 99 then (if a ≤ 98 then 0 else 537) else 0)) else
            (if a ≤ 103 then (if a ≤ 102 then (if a ≤ 101 then 1651 else 0) else 1619) else 0)) else
          (if a ≤ 112 then
            (if a ≤ 109 then (if a ≤ 108 then (if a ≤ 107 then 1558 else 0) else 1530) else 0) else
            (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 1475 else 0) else 0) else (if a ≤ 117 then (if a ≤ 116 then 288 else 0) else 3673)))) else
        (if a ≤ 130 then
          (if a ≤ 124 then
            (if a ≤ 121 then 0 else (if a ≤ 123 then (if a ≤ 122 then 0 else 2033) else 4033)) else
            (if a ≤ 127 then (if a ≤ 126 then (if a ≤ 125 then 4000 else 0) else 3938) else (if a ≤ 129 then (if a ≤ 128 then 3907 else 3655) else 3847))) else
          (if a ≤ 136 then
            (if a ≤ 133 then (if a ≤ 132 then (if a ≤ 131 then 3817 else 0) else 0) else (if a ≤ 135 then (if a ≤ 134 then 3732 else 1749) else 3677)) else
            (if a ≤ 139 then (if a ≤ 138 then (if a ≤ 137 then 3650 else 1967) else 3598) else 0)))) else
      (if a ≤ 165 then
        (if a ≤ 153 then
          (if a ≤ 147 then
            (if a ≤ 144 then (if a ≤ 143 then (if a ≤ 142 then 3522 else 2957) else 1737) else (if a ≤ 146 then (if a ≤ 145 then 0 else 3425) else 1701)) else
            (if a ≤ 150 then (if a ≤ 149 then (if a ≤ 148 then 3379 else 3356) else 0) else (if a ≤ 152 then (if a ≤ 151 then 3312 else 3290) else 1378))) else
          (if a ≤ 159 then
            (if a ≤ 156 then (if a ≤ 155 then (if a ≤ 154 then 0 else 3226) else 0) else (if a ≤ 158 then (if a ≤ 157 then 3185 else 3165) else 0)) else
            (if a ≤ 162 then (if a ≤ 161 then (if a ≤ 160 then 3125 else 3106) else 0) else (if a ≤ 164 then (if a ≤ 163 then 3068 else 3049) else 3031)))) else
        (if a ≤ 177 then
          (if a ≤ 171 then
            (if a ≤ 168 then (if a ≤ 167 then (if a ≤ 166 then 3013 else 2995) else 0) else (if a ≤ 170 then (if a ≤ 169 then 2959 else 4856) else 0)) else
            (if a ≤ 174 then (if a ≤ 173 then (if a ≤ 172 then 2907 else 2891) else 1725) else 0)) else
          (if a ≤ 183 then
            (if a ≤ 180 then (if a ≤ 179 then (if a ≤ 178 then 2809 else 2794) else 0) else (if a ≤ 182 then (if a ≤ 181 then 2763 else 0) else 4919)) else
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 2718 else 5406) else 5377) else (if a ≤ 187 then 5348 else 5320))))))) else
  (if a ≤ 283 then
    (if a ≤ 236 then
      (if a ≤ 212 then
        (if a ≤ 200 then
          (if a ≤ 194 then
            (if a ≤ 191 then (if a ≤ 190 then (if a ≤ 189 then 5292 else 5264) else 5236) else (if a ≤ 193 then (if a ≤ 192 then 5209 else 5182) else 5155)) else
            (if a ≤ 197 then (if a ≤ 196 then (if a ≤ 195 then 5129 else 5103) else 5077) else (if a ≤ 199 then (if a ≤ 198 then 5051 else 5026) else 5000))) else
          (if a ≤ 206 then
            (if a ≤ 203 then (if a ≤ 202 then (if a ≤ 201 then 4976 else 4951) else 4927) else (if a ≤ 205 then (if a ≤ 204 then 4902 else 4879) else 4855)) else
            (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785) else (if a ≤ 211 then (if a ≤ 210 then 4819 else 4740) else 4717)))) else
        (if a ≤ 224 then
          (if a ≤ 218 then
            (if a ≤ 215 then (if a ≤ 214 then (if a ≤ 213 then 4695 else 4673) else 4652) else (if a ≤ 217 then (if a ≤ 216 then 4630 else 4609) else 4588)) else
            (if a ≤ 221 then (if a ≤ 220 then (if a ≤ 219 then 4567 else 7442) else 4525) else (if a ≤ 223 then (if a ≤ 222 then 6757 else 4485) else 4465))) else
          (if a ≤ 230 then
            (if a ≤ 227 then (if a ≤ 226 then (if a ≤ 225 then 4445 else 4425) else 4406) else (if a ≤ 229 then (if a ≤ 228 then 6433 else 4367) else 5798)) else
            (if a ≤ 233 then (if a ≤ 232 then (if a ≤ 231 then 4330 else 4311) else 4292) else (if a ≤ 235 then (if a ≤ 234 then 5699 else 4256) else 4238))))) else
      (if a ≤ 260 then
        (if a ≤ 248 then
          (if a ≤ 242 then
            (if a ≤ 239 then (if a ≤ 238 then (if a ≤ 237 then 4220 else 4202) else 4185) else (if a ≤ 241 then (if a ≤ 240 then 6250 else 4150) else 5510)) else
            (if a ≤ 245 then (if a ≤ 244 then (if a ≤ 243 then 4116 else 4099) else 5588) else (if a ≤ 247 then (if a ≤ 246 then 6098 else 4049) else 4033))) else
          (if a ≤ 254 then
            (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 4017 else 4000) else 3985) else (if a ≤ 253 then (if a ≤ 252 then 7937 else 3953) else 3938)) else
            (if a ≤ 257 then (if a ≤ 256 then (if a ≤ 255 then 3969 else 3907) else 3892) else (if a ≤ 259 then (if a ≤ 258 then 4098 else 3862) else 3847)))) else
        (if a ≤ 272 then
          (if a ≤ 266 then
            (if a ≤ 263 then (if a ≤ 262 then (if a ≤ 261 then 3832 else 3817) else 3803) else (if a ≤ 265 then (if a ≤ 264 then 7576 else 3774) else 7519)) else
            (if a ≤ 269 then (if a ≤ 268 then (if a ≤ 267 then 3746 else 3732) else 3718) else (if a ≤ 271 then (if a ≤ 270 then 5659 else 3691) else 3677))) else
          (if a ≤ 278 then
            (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 4844 else 3650) else 4681) else (if a ≤ 277 then (if a ≤ 276 then 5280 else 3611) else 3598)) else
            (if a ≤ 281 then (if a ≤ 280 then (if a ≤ 279 then 3585 else 7441) else 3559) else (if a ≤ 282 then 8663 else 3534)))))) else
    (if a ≤ 330 then
      (if a ≤ 307 then
        (if a ≤ 295 then
          (if a ≤ 289 then
            (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 5264) else 4037) else (if a ≤ 288 then (if a ≤ 287 then 3485 else 5209) else 3461)) else
            (if a ≤ 292 then (if a ≤ 291 then (if a ≤ 290 then 6897 else 3437) else 3425) else (if a ≤ 294 then (if a ≤ 293 then 3413 else 5103) else 3390))) else
          (if a ≤ 301 then
            (if a ≤ 298 then (if a ≤ 297 then (if a ≤ 296 then 3379 else 4515) else 3356) else (if a ≤ 300 then (if a ≤ 299 then 3345 else 8889) else 3323)) else
            (if a ≤ 304 then (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else 3290) else (if a ≤ 306 then (if a ≤ 305 then 3279 else 5159) else 3258)))) else
        (if a ≤ 319 then
          (if a ≤ 313 then
            (if a ≤ 310 then (if a ≤ 309 then (if a ≤ 308 then 8659 else 3237) else 3226) else (if a ≤ 312 then (if a ≤ 311 then 3216 else 6411) else 3195)) else
            (if a ≤ 316 then (if a ≤ 315 then (if a ≤ 314 then 3185 else 4815) else 3165) else (if a ≤ 318 then (if a ≤ 317 then 3155 else 10378) else 3135))) else
          (if a ≤ 325 then
            (if a ≤ 322 then (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else 3106) else (if a ≤ 324 then (if a ≤ 323 then 3096 else 8231) else 3077)) else
            (if a ≤ 328 then (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else 3049) else (if a ≤ 329 then 3040 else 3031))))) else
      (if a ≤ 354 then
        (if a ≤ 342 then
          (if a ≤ 336 then
            (if a ≤ 333 then (if a ≤ 332 then (if a ≤ 331 then 3022 else 3013) else 3004) else (if a ≤ 335 then (if a ≤ 334 then 2995 else 2986) else 5953)) else
            (if a ≤ 339 then (if a ≤ 338 then (if a ≤ 337 then 2968 else 2959) else 2950) else (if a ≤ 341 then (if a ≤ 340 then 2942 else 2933) else 5848))) else
          (if a ≤ 348 then
            (if a ≤ 345 then (if a ≤ 344 then (if a ≤ 343 then 2916 else 2907) else 2899) else (if a ≤ 347 then (if a ≤ 346 then 2891 else 2882) else 4023)) else
            (if a ≤ 351 then (if a ≤ 350 then (if a ≤ 349 then 2866 else 5910) else 2850) else (if a ≤ 353 then (if a ≤ 352 then 5682 else 2833) else 5650)))) else
        (if a ≤ 366 then
          (if a ≤ 360 then
            (if a ≤ 357 then (if a ≤ 356 then (if a ≤ 355 then 2817 else 2809) else 4202) else (if a ≤ 359 then (if a ≤ 358 then 2794 else 2786) else 5556)) else
            (if a ≤ 363 then (if a ≤ 362 then (if a ≤ 361 then 2771 else 2763) else 2755) else (if a ≤ 365 then (if a ≤ 364 then 6146 else 2740) else 4099))) else
          (if a ≤ 372 then
            (if a ≤ 369 then (if a ≤ 368 then (if a ≤ 367 then 2725 else 2718) else 2711) else (if a ≤ 371 then (if a ≤ 370 then 2703 else 2696) else 2689)) else
            (if a ≤ 375 then (if a ≤ 374 then (if a ≤ 373 then 2681 else 2674) else 2667) else (if a ≤ 376 then 2660 else 2653))))))))
private theorem cert368 : BlockCertificate 368 377 1000000 weight368 := by decide +kernel
private theorem range368 : CheckedRange 368 377 := checked_range_of_weights weight368 cert368

private def weight378 (a : ℕ) : ℕ :=
  (if a ≤ 194 then
  (if a ≤ 97 then
    (if a ≤ 48 then
      (if a ≤ 24 then
        0 else
        (if a ≤ 36 then
          (if a ≤ 30 then
            (if a ≤ 27 then 0 else (if a ≤ 29 then (if a ≤ 28 then 0 else 1069) else 0)) else
            0) else
          (if a ≤ 42 then
            (if a ≤ 39 then (if a ≤ 38 then (if a ≤ 37 then 1995 else 0) else 0) else 0) else
            (if a ≤ 45 then (if a ≤ 44 then (if a ≤ 43 then 1717 else 0) else 0) else 0)))) else
      (if a ≤ 73 then
        (if a ≤ 61 then
          (if a ≤ 55 then
            (if a ≤ 52 then 0 else (if a ≤ 54 then (if a ≤ 53 then 1393 else 0) else 0)) else
            0) else
          0) else
        (if a ≤ 85 then
          (if a ≤ 79 then
            (if a ≤ 76 then (if a ≤ 75 then 0 else 147) else (if a ≤ 78 then 0 else 2110)) else
            (if a ≤ 82 then (if a ≤ 81 then 0 else 1801) else (if a ≤ 84 then (if a ≤ 83 then 2009 else 0) else 1915))) else
          (if a ≤ 91 then
            (if a ≤ 88 then 0 else (if a ≤ 90 then (if a ≤ 89 then 1873 else 0) else 0)) else
            (if a ≤ 94 then (if a ≤ 93 then 0 else 1571) else (if a ≤ 96 then 0 else 1719)))))) else
    (if a ≤ 146 then
      (if a ≤ 122 then
        (if a ≤ 110 then
          (if a ≤ 104 then
            (if a ≤ 101 then (if a ≤ 99 then 0 else (if a ≤ 100 then 0 else 1651)) else (if a ≤ 103 then (if a ≤ 102 then 0 else 1619) else 0)) else
            (if a ≤ 107 then (if a ≤ 106 then 0 else 1558) else (if a ≤ 109 then (if a ≤ 108 then 0 else 1530) else 0))) else
          (if a ≤ 116 then
            (if a ≤ 113 then (if a ≤ 112 then (if a ≤ 111 then 1502 else 0) else 1475) else 0) else
            (if a ≤ 119 then 0 else (if a ≤ 121 then (if a ≤ 120 then 0 else 1337) else 0)))) else
        (if a ≤ 134 then
          (if a ≤ 128 then
            (if a ≤ 125 then (if a ≤ 124 then (if a ≤ 123 then 1123 else 0) else 0) else (if a ≤ 127 then (if a ≤ 126 then 0 else 3938) else 3907)) else
            (if a ≤ 131 then (if a ≤ 130 then (if a ≤ 129 then 0 else 3847) else 3817) else (if a ≤ 133 then (if a ≤ 132 then 1894 else 0) else 3732))) else
          (if a ≤ 140 then
            (if a ≤ 137 then (if a ≤ 136 then (if a ≤ 135 then 0 else 3677) else 3650) else (if a ≤ 139 then (if a ≤ 138 then 5574 else 3598) else 0)) else
            (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 3344 else 3522) else 3497) else (if a ≤ 145 then (if a ≤ 144 then 1737 else 0) else 3425))))) else
      (if a ≤ 170 then
        (if a ≤ 158 then
          (if a ≤ 152 then
            (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 0 else 3379) else 3356) else (if a ≤ 151 then (if a ≤ 150 then 0 else 3312) else 3290)) else
            (if a ≤ 155 then (if a ≤ 154 then (if a ≤ 153 then 1634 else 0) else 3226) else (if a ≤ 157 then (if a ≤ 156 then 2315 else 3185) else 3165))) else
          (if a ≤ 164 then
            (if a ≤ 161 then (if a ≤ 160 then (if a ≤ 159 then 1573 else 4931) else 0) else (if a ≤ 163 then (if a ≤ 162 then 3535 else 3068) else 3049)) else
            (if a ≤ 167 then (if a ≤ 166 then (if a ≤ 165 then 1564 else 3013) else 2995) else (if a ≤ 169 then (if a ≤ 168 then 1489 else 1768) else 2167)))) else
        (if a ≤ 182 then
          (if a ≤ 176 then
            (if a ≤ 173 then (if a ≤ 172 then (if a ≤ 171 then 0 else 2907) else 2891) else 0) else
            (if a ≤ 179 then (if a ≤ 178 then (if a ≤ 177 then 0 else 2809) else 2794) else (if a ≤ 181 then (if a ≤ 180 then 0 else 2763) else 0))) else
          (if a ≤ 188 then
            (if a ≤ 185 then (if a ≤ 184 then (if a ≤ 183 then 0 else 2718) else 2703) else (if a ≤ 187 then (if a ≤ 186 then 6617 else 2674) else 2660)) else
            (if a ≤ 191 then (if a ≤ 190 then (if a ≤ 189 then 2646 else 5264) else 5236) else (if a ≤ 193 then (if a ≤ 192 then 5209 else 5182) else 5155))))))) else
  (if a ≤ 291 then
    (if a ≤ 243 then
      (if a ≤ 219 then
        (if a ≤ 207 then
          (if a ≤ 201 then
            (if a ≤ 198 then (if a ≤ 196 then (if a ≤ 195 then 5129 else 5103) else (if a ≤ 197 then 5077 else 5587)) else (if a ≤ 200 then (if a ≤ 199 then 5026 else 5000) else 4976)) else
            (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 4902) else (if a ≤ 206 then (if a ≤ 205 then 4879 else 4855) else 4831))) else
          (if a ≤ 213 then
            (if a ≤ 210 then (if a ≤ 209 then (if a ≤ 208 then 4808 else 4785) else 4762) else (if a ≤ 212 then (if a ≤ 211 then 4740 else 4717) else 4695)) else
            (if a ≤ 216 then (if a ≤ 215 then (if a ≤ 214 then 4673 else 4652) else 4630) else (if a ≤ 218 then (if a ≤ 217 then 4609 else 4588) else 4567)))) else
        (if a ≤ 231 then
          (if a ≤ 225 then
            (if a ≤ 222 then (if a ≤ 221 then (if a ≤ 220 then 5276 else 4525) else 4505) else (if a ≤ 224 then (if a ≤ 223 then 4485 else 4465) else 4445)) else
            (if a ≤ 228 then (if a ≤ 227 then (if a ≤ 226 then 4425 else 4406) else 6433) else (if a ≤ 230 then (if a ≤ 229 then 4367 else 4348) else 6494))) else
          (if a ≤ 237 then
            (if a ≤ 234 then (if a ≤ 233 then (if a ≤ 232 then 4311 else 4292) else 5699) else (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else 4220)) else
            (if a ≤ 240 then (if a ≤ 239 then (if a ≤ 238 then 4202 else 4185) else 4445) else (if a ≤ 242 then (if a ≤ 241 then 4150 else 4174) else 4116))))) else
      (if a ≤ 267 then
        (if a ≤ 255 then
          (if a ≤ 249 then
            (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 4099 else 5588) else 4298) else (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else 4017)) else
            (if a ≤ 252 then (if a ≤ 251 then (if a ≤ 250 then 5334 else 3985) else 5953) else (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else 3969))) else
          (if a ≤ 261 then
            (if a ≤ 258 then (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else 7752) else (if a ≤ 260 then (if a ≤ 259 then 3862 else 3847) else 3832)) else
            (if a ≤ 264 then (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else 5682) else (if a ≤ 266 then (if a ≤ 265 then 3774 else 7519) else 3746)))) else
        (if a ≤ 279 then
          (if a ≤ 273 then
            (if a ≤ 270 then (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else 7408) else (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else 5495)) else
            (if a ≤ 276 then (if a ≤ 275 then (if a ≤ 274 then 3650 else 6846) else 5435) else (if a ≤ 278 then (if a ≤ 277 then 3611 else 3598) else 3585))) else
          (if a ≤ 285 then
            (if a ≤ 282 then (if a ≤ 281 then (if a ≤ 280 then 7441 else 3559) else 3749) else (if a ≤ 284 then (if a ≤ 283 then 3534 else 3522) else 5264)) else
            (if a ≤ 288 then (if a ≤ 287 then (if a ≤ 286 then 3497 else 3485) else 5209) else (if a ≤ 290 then (if a ≤ 289 then 3461 else 6897) else 3437)))))) else
    (if a ≤ 340 then
      (if a ≤ 316 then
        (if a ≤ 304 then
          (if a ≤ 298 then
            (if a ≤ 295 then (if a ≤ 293 then (if a ≤ 292 then 3425 else 3413) else (if a ≤ 294 then 6803 else 3390)) else (if a ≤ 297 then (if a ≤ 296 then 3379 else 4515) else 3356)) else
            (if a ≤ 301 then (if a ≤ 300 then (if a ≤ 299 then 3345 else 6667) else 3323) else (if a ≤ 303 then (if a ≤ 302 then 3312 else 3301) else 3290))) else
          (if a ≤ 310 then
            (if a ≤ 307 then (if a ≤ 306 then (if a ≤ 305 then 3279 else 4902) else 3258) else (if a ≤ 309 then (if a ≤ 308 then 6494 else 3237) else 3226)) else
            (if a ≤ 313 then (if a ≤ 312 then (if a ≤ 311 then 3216 else 4808) else 3195) else (if a ≤ 315 then (if a ≤ 314 then 3185 else 4815) else 3165)))) else
        (if a ≤ 328 then
          (if a ≤ 322 then
            (if a ≤ 319 then (if a ≤ 318 then (if a ≤ 317 then 3155 else 4717) else 3135) else (if a ≤ 321 then (if a ≤ 320 then 3125 else 3116) else 6212)) else
            (if a ≤ 325 then (if a ≤ 324 then (if a ≤ 323 then 3096 else 4696) else 3077) else (if a ≤ 327 then (if a ≤ 326 then 3068 else 3059) else 3049))) else
          (if a ≤ 334 then
            (if a ≤ 331 then (if a ≤ 330 then (if a ≤ 329 then 3040 else 4498) else 3022) else (if a ≤ 333 then (if a ≤ 332 then 3013 else 3004) else 2995)) else
            (if a ≤ 337 then (if a ≤ 336 then (if a ≤ 335 then 2986 else 4465) else 2968) else (if a ≤ 339 then (if a ≤ 338 then 4151 else 2950) else 3716))))) else
      (if a ≤ 364 then
        (if a ≤ 352 then
          (if a ≤ 346 then
            (if a ≤ 343 then (if a ≤ 342 then (if a ≤ 341 then 2933 else 5848) else 2916) else (if a ≤ 345 then (if a ≤ 344 then 2907 else 4348) else 2891)) else
            (if a ≤ 349 then (if a ≤ 348 then (if a ≤ 347 then 2882 else 7663) else 2866) else (if a ≤ 351 then (if a ≤ 350 then 5967 else 2850) else 5682))) else
          (if a ≤ 358 then
            (if a ≤ 355 then (if a ≤ 354 then (if a ≤ 353 then 2833 else 9323) else 2817) else (if a ≤ 357 then (if a ≤ 356 then 2809 else 4202) else 2794)) else
            (if a ≤ 361 then (if a ≤ 360 then (if a ≤ 359 then 2786 else 5556) else 2771) else (if a ≤ 363 then (if a ≤ 362 then 2763 else 2755) else 5495)))) else
        (if a ≤ 376 then
          (if a ≤ 370 then
            (if a ≤ 367 then (if a ≤ 366 then (if a ≤ 365 then 2740 else 9017) else 2725) else (if a ≤ 369 then (if a ≤ 368 then 2718 else 2711) else 2703)) else
            (if a ≤ 373 then (if a ≤ 372 then (if a ≤ 371 then 2696 else 4033) else 2681) else (if a ≤ 375 then (if a ≤ 374 then 2674 else 2667) else 2660))) else
          (if a ≤ 382 then
            (if a ≤ 379 then (if a ≤ 378 then (if a ≤ 377 then 2653 else 2646) else 2639) else (if a ≤ 381 then (if a ≤ 380 then 2632 else 2625) else 2618)) else
            (if a ≤ 385 then (if a ≤ 384 then (if a ≤ 383 then 2611 else 2605) else 2598) else (if a ≤ 387 then (if a ≤ 386 then 2591 else 2584) else 2578))))))))
private theorem cert378 : BlockCertificate 378 388 1000000 weight378 := by decide +kernel
private theorem range378 : CheckedRange 378 388 := checked_range_of_weights weight378 cert378

theorem window_358_388 : CheckedRange 358 388 :=
  (adjacent_ranges range358 (adjacent_ranges range368 range378))

end Erdos542Packing
