module
public import Blocks

public section
namespace Erdos542Packing
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def weight279 (a : ℕ) : ℕ :=
  (if a ≤ 142 then
  (if a ≤ 71 then
    (if a ≤ 35 then
      (if a ≤ 17 then
        0 else
        (if a ≤ 26 then
          0 else
          (if a ≤ 31 then
            (if a ≤ 29 then (if a ≤ 28 then 0 else 1588) else 0) else
            0))) else
      (if a ≤ 53 then
        (if a ≤ 44 then
          (if a ≤ 40 then
            0 else
            (if a ≤ 42 then 0 else (if a ≤ 43 then 5039 else 0))) else
          0) else
        (if a ≤ 62 then
          (if a ≤ 58 then
            0 else
            (if a ≤ 60 then (if a ≤ 59 then 2825 else 0) else (if a ≤ 61 then 2733 else 2381))) else
          (if a ≤ 67 then
            (if a ≤ 65 then 0 else (if a ≤ 66 then 0 else 2488)) else
            (if a ≤ 69 then (if a ≤ 68 then 2451 else 2416) else (if a ≤ 70 then 0 else 2348)))))) else
    (if a ≤ 107 then
      (if a ≤ 89 then
        (if a ≤ 80 then
          (if a ≤ 76 then
            (if a ≤ 74 then (if a ≤ 73 then (if a ≤ 72 then 0 else 2284) else 1995) else 0) else
            (if a ≤ 78 then (if a ≤ 77 then 307 else 0) else (if a ≤ 79 then 2110 else 0))) else
          (if a ≤ 85 then
            (if a ≤ 83 then (if a ≤ 82 then (if a ≤ 81 then 2058 else 2033) else 2009) else 0) else
            (if a ≤ 87 then 0 else (if a ≤ 88 then 0 else 1873)))) else
        (if a ≤ 98 then
          (if a ≤ 94 then
            (if a ≤ 92 then 0 else (if a ≤ 93 then 1485 else 5320)) else
            (if a ≤ 96 then (if a ≤ 95 then 5264 else 2605) else (if a ≤ 97 then 5155 else 0))) else
          (if a ≤ 103 then
            (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 2132 else 0) else 4951) else (if a ≤ 102 then 7542 else 4855)) else
            (if a ≤ 105 then (if a ≤ 104 then 4808 else 2580) else (if a ≤ 106 then 4717 else 4673))))) else
      (if a ≤ 125 then
        (if a ≤ 116 then
          (if a ≤ 112 then
            (if a ≤ 110 then (if a ≤ 109 then (if a ≤ 108 then 0 else 4588) else 0) else (if a ≤ 111 then 0 else 2302)) else
            (if a ≤ 114 then (if a ≤ 113 then 4425 else 0) else (if a ≤ 115 then 0 else 4311))) else
          (if a ≤ 121 then
            (if a ≤ 119 then (if a ≤ 118 then (if a ≤ 117 then 1801 else 4238) else 0) else (if a ≤ 120 then 2500 else 0)) else
            (if a ≤ 123 then (if a ≤ 122 then 4099 else 7318) else (if a ≤ 124 then 4033 else 4000)))) else
        (if a ≤ 134 then
          (if a ≤ 130 then
            (if a ≤ 128 then (if a ≤ 127 then (if a ≤ 126 then 0 else 3938) else 3907) else (if a ≤ 129 then 0 else 6350)) else
            (if a ≤ 132 then (if a ≤ 131 then 3817 else 0) else (if a ≤ 133 then 0 else 3732))) else
          (if a ≤ 138 then (if a ≤ 136 then (if a ≤ 135 then 3792 else 3677) else (if a ≤ 137 then 3650 else 0)) else (if a ≤ 140 then (if a ≤ 139 then 3598 else 9252) else (if a ≤ 141 then 7093 else 7043))))))) else
  (if a ≤ 214 then
    (if a ≤ 178 then
      (if a ≤ 160 then
        (if a ≤ 151 then
          (if a ≤ 147 then
            (if a ≤ 145 then (if a ≤ 144 then (if a ≤ 143 then 6994 else 6945) else 6897) else (if a ≤ 146 then 6850 else 6803)) else
            (if a ≤ 149 then (if a ≤ 148 then 6757 else 6712) else (if a ≤ 150 then 6667 else 6623))) else
          (if a ≤ 156 then
            (if a ≤ 154 then (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 6494) else (if a ≤ 155 then 6452 else 6411)) else
            (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else (if a ≤ 159 then 6290 else 6394)))) else
        (if a ≤ 169 then
          (if a ≤ 165 then
            (if a ≤ 163 then (if a ≤ 162 then (if a ≤ 161 then 6212 else 6173) else 6135) else (if a ≤ 164 then 6098 else 6061)) else
            (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else (if a ≤ 168 then 8929 else 5918))) else
          (if a ≤ 174 then
            (if a ≤ 172 then (if a ≤ 171 then (if a ≤ 170 then 5883 else 5848) else 5814) else (if a ≤ 173 then 5781 else 8621)) else
            (if a ≤ 176 then (if a ≤ 175 then 5715 else 5682) else (if a ≤ 177 then 5650 else 5618))))) else
      (if a ≤ 196 then
        (if a ≤ 187 then
          (if a ≤ 183 then
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 8060) else 5525) else (if a ≤ 182 then 5495 else 5465)) else
            (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 5684 else 5348))) else
          (if a ≤ 192 then
            (if a ≤ 190 then (if a ≤ 189 then (if a ≤ 188 then 5320 else 7937) else 5264) else (if a ≤ 191 then 5236 else 7813)) else
            (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else (if a ≤ 195 then 5190 else 10205)))) else
        (if a ≤ 205 then
          (if a ≤ 201 then
            (if a ≤ 199 then (if a ≤ 198 then (if a ≤ 197 then 5077 else 7970) else 5026) else (if a ≤ 200 then 10000 else 4976)) else
            (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else (if a ≤ 204 then 4902 else 4879))) else
          (if a ≤ 210 then
            (if a ≤ 208 then (if a ≤ 207 then (if a ≤ 206 then 4855 else 4831) else 4808) else (if a ≤ 209 then 4785 else 6945)) else
            (if a ≤ 212 then (if a ≤ 211 then 4740 else 4717) else (if a ≤ 213 then 4695 else 4673)))))) else
    (if a ≤ 250 then
      (if a ≤ 232 then
        (if a ≤ 223 then
          (if a ≤ 219 then
            (if a ≤ 217 then (if a ≤ 216 then (if a ≤ 215 then 4652 else 9260) else 4609) else (if a ≤ 218 then 4588 else 4567)) else
            (if a ≤ 221 then (if a ≤ 220 then 9091 else 4525) else (if a ≤ 222 then 9010 else 4485))) else
          (if a ≤ 228 then
            (if a ≤ 226 then (if a ≤ 225 then (if a ≤ 224 then 6628 else 6667) else 4425) else (if a ≤ 227 then 4406 else 11696)) else
            (if a ≤ 230 then (if a ≤ 229 then 4367 else 13387) else (if a ≤ 231 then 6187 else 4311)))) else
        (if a ≤ 241 then
          (if a ≤ 237 then
            (if a ≤ 235 then (if a ≤ 234 then (if a ≤ 233 then 4292 else 6747) else 4256) else (if a ≤ 236 then 4238 else 4220)) else
            (if a ≤ 239 then (if a ≤ 238 then 8404 else 4185) else (if a ≤ 240 then 6107 else 4150))) else
          (if a ≤ 246 then
            (if a ≤ 244 then (if a ≤ 243 then (if a ≤ 242 then 8265 else 4116) else 4099) else (if a ≤ 245 then 4082 else 4066)) else
            (if a ≤ 248 then (if a ≤ 247 then 4049 else 4033) else (if a ≤ 249 then 4017 else 4000))))) else
      (if a ≤ 268 then
        (if a ≤ 259 then
          (if a ≤ 255 then
            (if a ≤ 253 then (if a ≤ 252 then (if a ≤ 251 then 3985 else 7937) else 3953) else (if a ≤ 254 then 3938 else 5883)) else
            (if a ≤ 257 then (if a ≤ 256 then 3907 else 3892) else (if a ≤ 258 then 7752 else 3862))) else
          (if a ≤ 264 then
            (if a ≤ 262 then (if a ≤ 261 then (if a ≤ 260 then 3847 else 3832) else 3817) else (if a ≤ 263 then 3803 else 7955)) else
            (if a ≤ 266 then (if a ≤ 265 then 3774 else 9150) else (if a ≤ 267 then 3746 else 3732)))) else
        (if a ≤ 277 then
          (if a ≤ 273 then
            (if a ≤ 271 then (if a ≤ 270 then (if a ≤ 269 then 3718 else 3704) else 3691) else (if a ≤ 272 then 3677 else 5495)) else
            (if a ≤ 275 then (if a ≤ 274 then 3650 else 3637) else (if a ≤ 276 then 7247 else 3611))) else
          (if a ≤ 281 then (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else (if a ≤ 280 then 3572 else 3559)) else (if a ≤ 283 then (if a ≤ 282 then 3547 else 3534) else (if a ≤ 284 then 3522 else 3509))))))))
private theorem cert279 : BlockCertificate 279 285 1000000 weight279 := by decide +kernel
private theorem range279 : CheckedRange 279 285 := checked_range_of_weights weight279 cert279

private def weight286 (a : ℕ) : ℕ :=
  (if a ≤ 146 then
  (if a ≤ 73 then
    (if a ≤ 36 then
      0 else
      (if a ≤ 55 then
        (if a ≤ 46 then
          (if a ≤ 41 then
            (if a ≤ 39 then (if a ≤ 38 then (if a ≤ 37 then 1995 else 0) else 0) else (if a ≤ 40 then 0 else 5285)) else
            0) else
          0) else
        (if a ≤ 64 then
          (if a ≤ 60 then
            (if a ≤ 58 then 0 else (if a ≤ 59 then 2825 else 0)) else
            (if a ≤ 62 then (if a ≤ 61 then 2733 else 0) else 0)) else
          (if a ≤ 69 then
            (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0) else
            (if a ≤ 71 then (if a ≤ 70 then 0 else 2348) else (if a ≤ 72 then 0 else 2284)))))) else
    (if a ≤ 110 then
      (if a ≤ 92 then
        (if a ≤ 83 then
          (if a ≤ 78 then
            0 else
            (if a ≤ 81 then (if a ≤ 80 then (if a ≤ 79 then 2110 else 0) else 2058) else (if a ≤ 82 then 0 else 2009))) else
          (if a ≤ 88 then
            (if a ≤ 86 then (if a ≤ 85 then 0 else 5039) else 0) else
            (if a ≤ 90 then (if a ≤ 89 then 1873 else 0) else (if a ≤ 91 then 0 else 1812)))) else
        (if a ≤ 101 then
          (if a ≤ 97 then
            (if a ≤ 95 then (if a ≤ 94 then (if a ≤ 93 then 1485 else 1774) else 6309) else (if a ≤ 96 then 0 else 5155)) else
            (if a ≤ 99 then 0 else (if a ≤ 100 then 0 else 4951))) else
          (if a ≤ 106 then
            (if a ≤ 104 then (if a ≤ 103 then (if a ≤ 102 then 0 else 4855) else 4808) else (if a ≤ 105 then 0 else 4717)) else
            (if a ≤ 108 then (if a ≤ 107 then 4673 else 2315) else (if a ≤ 109 then 4588 else 0))))) else
      (if a ≤ 128 then
        (if a ≤ 119 then
          (if a ≤ 115 then
            (if a ≤ 113 then (if a ≤ 112 then (if a ≤ 111 then 2253 else 0) else 4425) else (if a ≤ 114 then 0 else 4348)) else
            (if a ≤ 117 then (if a ≤ 116 then 4311 else 2137) else (if a ≤ 118 then 4238 else 4202))) else
          (if a ≤ 124 then
            (if a ≤ 122 then (if a ≤ 121 then (if a ≤ 120 then 2357 else 0) else 4099) else (if a ≤ 123 then 0 else 4033)) else
            (if a ≤ 126 then (if a ≤ 125 then 4000 else 0) else (if a ≤ 127 then 3938 else 3907)))) else
        (if a ≤ 137 then
          (if a ≤ 133 then
            (if a ≤ 131 then (if a ≤ 130 then (if a ≤ 129 then 3876 else 6350) else 3817) else (if a ≤ 132 then 0 else 1818)) else
            (if a ≤ 135 then (if a ≤ 134 then 3732 else 3792) else (if a ≤ 136 then 3677 else 3650))) else
          (if a ≤ 142 then
            (if a ≤ 140 then (if a ≤ 139 then (if a ≤ 138 then 8919 else 3598) else 0) else (if a ≤ 141 then 6383 else 3522)) else
            (if a ≤ 144 then (if a ≤ 143 then 0 else 6945) else (if a ≤ 145 then 6897 else 6850))))))) else
  (if a ≤ 219 then
    (if a ≤ 183 then
      (if a ≤ 165 then
        (if a ≤ 156 then
          (if a ≤ 151 then
            (if a ≤ 149 then (if a ≤ 148 then (if a ≤ 147 then 6803 else 6757) else 6712) else (if a ≤ 150 then 6667 else 6623)) else
            (if a ≤ 154 then (if a ≤ 153 then (if a ≤ 152 then 6579 else 6536) else 6801) else (if a ≤ 155 then 6452 else 6411))) else
          (if a ≤ 161 then
            (if a ≤ 159 then (if a ≤ 158 then (if a ≤ 157 then 6370 else 6330) else 6290) else (if a ≤ 160 then 6250 else 6212)) else
            (if a ≤ 163 then (if a ≤ 162 then 6173 else 6135) else (if a ≤ 164 then 6098 else 6061)))) else
        (if a ≤ 174 then
          (if a ≤ 170 then
            (if a ≤ 168 then (if a ≤ 167 then (if a ≤ 166 then 6025 else 5989) else 5953) else (if a ≤ 169 then 5918 else 7844)) else
            (if a ≤ 172 then (if a ≤ 171 then 5848 else 5814) else (if a ≤ 173 then 5781 else 10208))) else
          (if a ≤ 179 then
            (if a ≤ 177 then (if a ≤ 176 then (if a ≤ 175 then 5715 else 5682) else 5650) else (if a ≤ 178 then 5618 else 5587)) else
            (if a ≤ 181 then (if a ≤ 180 then 8060 else 5525) else (if a ≤ 182 then 5495 else 5465))))) else
      (if a ≤ 201 then
        (if a ≤ 192 then
          (if a ≤ 188 then
            (if a ≤ 186 then (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else 8065) else (if a ≤ 187 then 5348 else 5320)) else
            (if a ≤ 190 then (if a ≤ 189 then 7937 else 5264) else (if a ≤ 191 then 5236 else 10417))) else
          (if a ≤ 197 then
            (if a ≤ 195 then (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else 5190) else (if a ≤ 196 then 10205 else 5077)) else
            (if a ≤ 199 then (if a ≤ 198 then 10102 else 5026) else (if a ≤ 200 then 10000 else 4976)))) else
        (if a ≤ 210 then
          (if a ≤ 206 then
            (if a ≤ 204 then (if a ≤ 203 then (if a ≤ 202 then 4951 else 4927) else 14895) else (if a ≤ 205 then 4879 else 4855)) else
            (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else (if a ≤ 209 then 4785 else 9921))) else
          (if a ≤ 215 then
            (if a ≤ 213 then (if a ≤ 212 then (if a ≤ 211 then 4740 else 4717) else 4695) else (if a ≤ 214 then 4673 else 4652)) else
            (if a ≤ 217 then (if a ≤ 216 then 6945 else 4609) else (if a ≤ 218 then 4588 else 4567)))))) else
    (if a ≤ 256 then
      (if a ≤ 238 then
        (if a ≤ 229 then
          (if a ≤ 224 then
            (if a ≤ 222 then (if a ≤ 221 then (if a ≤ 220 then 9091 else 4525) else 6757) else (if a ≤ 223 then 4485 else 8929)) else
            (if a ≤ 227 then (if a ≤ 226 then (if a ≤ 225 then 6667 else 4425) else 4406) else (if a ≤ 228 then 8772 else 4367))) else
          (if a ≤ 234 then
            (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 4348 else 6187) else 4311) else (if a ≤ 233 then 4292 else 6411)) else
            (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else (if a ≤ 237 then 4220 else 4202)))) else
        (if a ≤ 247 then
          (if a ≤ 243 then
            (if a ≤ 241 then (if a ≤ 240 then (if a ≤ 239 then 4185 else 6250) else 4150) else (if a ≤ 242 then 8265 else 4116)) else
            (if a ≤ 245 then (if a ≤ 244 then 4099 else 5794) else (if a ≤ 246 then 8131 else 4049))) else
          (if a ≤ 252 then
            (if a ≤ 250 then (if a ≤ 249 then (if a ≤ 248 then 4033 else 4017) else 4000) else (if a ≤ 251 then 3985 else 7937)) else
            (if a ≤ 254 then (if a ≤ 253 then 3953 else 3938) else (if a ≤ 255 then 3922 else 3907))))) else
      (if a ≤ 274 then
        (if a ≤ 265 then
          (if a ≤ 261 then
            (if a ≤ 259 then (if a ≤ 258 then (if a ≤ 257 then 3892 else 3876) else 3862) else (if a ≤ 260 then 3847 else 3832)) else
            (if a ≤ 263 then (if a ≤ 262 then 3817 else 3803) else (if a ≤ 264 then 7955 else 3774))) else
          (if a ≤ 270 then
            (if a ≤ 268 then (if a ≤ 267 then (if a ≤ 266 then 5702 else 3746) else 3732) else (if a ≤ 269 then 3718 else 3704)) else
            (if a ≤ 272 then (if a ≤ 271 then 3691 else 3677) else (if a ≤ 273 then 5495 else 3650)))) else
        (if a ≤ 283 then
          (if a ≤ 279 then
            (if a ≤ 277 then (if a ≤ 276 then (if a ≤ 275 then 3637 else 3624) else 3611) else (if a ≤ 278 then 3598 else 3585)) else
            (if a ≤ 281 then (if a ≤ 280 then 7143 else 3559) else (if a ≤ 282 then 3547 else 3534))) else
          (if a ≤ 288 then
            (if a ≤ 286 then (if a ≤ 285 then (if a ≤ 284 then 3522 else 3509) else 6994) else (if a ≤ 287 then 3485 else 3473)) else
            (if a ≤ 290 then (if a ≤ 289 then 3461 else 3449) else (if a ≤ 291 then 3437 else 3425))))))))
private theorem cert286 : BlockCertificate 286 292 1000000 weight286 := by decide +kernel
private theorem range286 : CheckedRange 286 292 := checked_range_of_weights weight286 cert286

private def weight293 (a : ℕ) : ℕ :=
  (if a ≤ 149 then
  (if a ≤ 74 then
    (if a ≤ 37 then
      (if a ≤ 18 then
        0 else
        (if a ≤ 28 then
          0 else
          (if a ≤ 33 then
            (if a ≤ 31 then (if a ≤ 30 then (if a ≤ 29 then 2546 else 0) else 0) else 0) else
            0))) else
      (if a ≤ 56 then
        (if a ≤ 47 then
          (if a ≤ 42 then
            (if a ≤ 40 then 0 else (if a ≤ 41 then 1801 else 0)) else
            (if a ≤ 45 then 0 else (if a ≤ 46 then 363 else 4610))) else
          0) else
        (if a ≤ 65 then
          (if a ≤ 61 then
            (if a ≤ 59 then (if a ≤ 58 then 0 else 2825) else (if a ≤ 60 then 274 else 2733)) else
            (if a ≤ 63 then 0 else (if a ≤ 64 then 0 else 2504))) else
          (if a ≤ 70 then
            (if a ≤ 68 then (if a ≤ 67 then (if a ≤ 66 then 0 else 2488) else 0) else (if a ≤ 69 then 6745 else 1713)) else
            (if a ≤ 72 then (if a ≤ 71 then 2348 else 0) else (if a ≤ 73 then 2284 else 1995)))))) else
    (if a ≤ 112 then
      (if a ≤ 93 then
        (if a ≤ 84 then
          (if a ≤ 79 then
            (if a ≤ 77 then (if a ≤ 76 then 0 else 307) else (if a ≤ 78 then 0 else 2110)) else
            (if a ≤ 82 then (if a ≤ 81 then (if a ≤ 80 then 0 else 2058) else 0) else (if a ≤ 83 then 2009 else 0))) else
          (if a ≤ 89 then
            (if a ≤ 87 then (if a ≤ 86 then (if a ≤ 85 then 0 else 5039) else 1916) else (if a ≤ 88 then 0 else 1873)) else
            0)) else
        (if a ≤ 103 then
          (if a ≤ 98 then
            (if a ≤ 96 then (if a ≤ 95 then (if a ≤ 94 then 0 else 6309) else 0) else (if a ≤ 97 then 1719 else 0)) else
            (if a ≤ 101 then (if a ≤ 100 then (if a ≤ 99 then 2905 else 5000) else 4951) else (if a ≤ 102 then 2451 else 4855))) else
          (if a ≤ 108 then
            (if a ≤ 106 then (if a ≤ 105 then (if a ≤ 104 then 4808 else 0) else 4717) else (if a ≤ 107 then 4673 else 0)) else
            (if a ≤ 110 then (if a ≤ 109 then 4588 else 0) else (if a ≤ 111 then 4248 else 0))))) else
      (if a ≤ 131 then
        (if a ≤ 122 then
          (if a ≤ 117 then
            (if a ≤ 115 then (if a ≤ 114 then (if a ≤ 113 then 4425 else 0) else 0) else (if a ≤ 116 then 4311 else 2137)) else
            (if a ≤ 120 then (if a ≤ 119 then (if a ≤ 118 then 4238 else 0) else 0) else (if a ≤ 121 then 0 else 4099))) else
          (if a ≤ 127 then
            (if a ≤ 125 then (if a ≤ 124 then (if a ≤ 123 then 2033 else 4033) else 0) else (if a ≤ 126 then 1985 else 3938)) else
            (if a ≤ 129 then (if a ≤ 128 then 3907 else 0) else (if a ≤ 130 then 3847 else 3817)))) else
        (if a ≤ 140 then
          (if a ≤ 136 then
            (if a ≤ 134 then (if a ≤ 133 then 0 else 3732) else (if a ≤ 135 then 0 else 3677)) else
            (if a ≤ 138 then (if a ≤ 137 then 3650 else 0) else (if a ≤ 139 then 3598 else 0))) else
          (if a ≤ 145 then
            (if a ≤ 143 then (if a ≤ 142 then (if a ≤ 141 then 1774 else 3522) else 0) else (if a ≤ 144 then 0 else 3449)) else
            (if a ≤ 147 then (if a ≤ 146 then 3425 else 6803) else (if a ≤ 148 then 6757 else 6712))))))) else
  (if a ≤ 224 then
    (if a ≤ 187 then
      (if a ≤ 168 then
        (if a ≤ 159 then
          (if a ≤ 154 then
            (if a ≤ 152 then (if a ≤ 151 then (if a ≤ 150 then 6667 else 6623) else 6579) else (if a ≤ 153 then 6536 else 6494)) else
            (if a ≤ 157 then (if a ≤ 156 then (if a ≤ 155 then 6452 else 6411) else 6370) else (if a ≤ 158 then 6330 else 6290))) else
          (if a ≤ 164 then
            (if a ≤ 162 then (if a ≤ 161 then (if a ≤ 160 then 6250 else 6212) else 6173) else (if a ≤ 163 then 6135 else 6098)) else
            (if a ≤ 166 then (if a ≤ 165 then 6061 else 6025) else (if a ≤ 167 then 5989 else 5953)))) else
        (if a ≤ 178 then
          (if a ≤ 173 then
            (if a ≤ 171 then (if a ≤ 170 then (if a ≤ 169 then 5918 else 5883) else 5848) else (if a ≤ 172 then 5814 else 5781)) else
            (if a ≤ 176 then (if a ≤ 175 then (if a ≤ 174 then 5748 else 5715) else 5682) else (if a ≤ 177 then 5650 else 5618))) else
          (if a ≤ 183 then
            (if a ≤ 181 then (if a ≤ 180 then (if a ≤ 179 then 5587 else 8060) else 5525) else (if a ≤ 182 then 5495 else 5465)) else
            (if a ≤ 185 then (if a ≤ 184 then 5435 else 5406) else (if a ≤ 186 then 9550 else 5348))))) else
      (if a ≤ 206 then
        (if a ≤ 197 then
          (if a ≤ 192 then
            (if a ≤ 190 then (if a ≤ 189 then (if a ≤ 188 then 5320 else 7937) else 5264) else (if a ≤ 191 then 5236 else 7813)) else
            (if a ≤ 195 then (if a ≤ 194 then (if a ≤ 193 then 5182 else 5155) else 5190) else (if a ≤ 196 then 10205 else 5077))) else
          (if a ≤ 202 then
            (if a ≤ 200 then (if a ≤ 199 then (if a ≤ 198 then 7197 else 5026) else 5000) else (if a ≤ 201 then 4976 else 4951)) else
            (if a ≤ 204 then (if a ≤ 203 then 4927 else 7353) else (if a ≤ 205 then 4879 else 4855)))) else
        (if a ≤ 215 then
          (if a ≤ 211 then
            (if a ≤ 209 then (if a ≤ 208 then (if a ≤ 207 then 4831 else 4808) else 4785) else (if a ≤ 210 then 9921 else 4740)) else
            (if a ≤ 213 then (if a ≤ 212 then 4717 else 4695) else (if a ≤ 214 then 4673 else 4652))) else
          (if a ≤ 220 then
            (if a ≤ 218 then (if a ≤ 217 then (if a ≤ 216 then 9260 else 4609) else 4588) else (if a ≤ 219 then 4567 else 9091)) else
            (if a ≤ 222 then (if a ≤ 221 then 4525 else 4762) else (if a ≤ 223 then 4485 else 8929)))))) else
    (if a ≤ 262 then
      (if a ≤ 243 then
        (if a ≤ 234 then
          (if a ≤ 229 then
            (if a ≤ 227 then (if a ≤ 226 then (if a ≤ 225 then 6667 else 4425) else 4406) else (if a ≤ 228 then 8772 else 4367)) else
            (if a ≤ 232 then (if a ≤ 231 then (if a ≤ 230 then 8696 else 6187) else 4311) else (if a ≤ 233 then 4292 else 6411))) else
          (if a ≤ 239 then
            (if a ≤ 237 then (if a ≤ 236 then (if a ≤ 235 then 4256 else 4238) else 4220) else (if a ≤ 238 then 8404 else 4185)) else
            (if a ≤ 241 then (if a ≤ 240 then 8334 else 4150) else (if a ≤ 242 then 8265 else 4116)))) else
        (if a ≤ 253 then
          (if a ≤ 248 then
            (if a ≤ 246 then (if a ≤ 245 then (if a ≤ 244 then 4099 else 4082) else 6098) else (if a ≤ 247 then 4049 else 4033)) else
            (if a ≤ 251 then (if a ≤ 250 then (if a ≤ 249 then 4017 else 8000) else 3985) else (if a ≤ 252 then 5953 else 3953))) else
          (if a ≤ 258 then
            (if a ≤ 256 then (if a ≤ 255 then (if a ≤ 254 then 3938 else 5883) else 3907) else (if a ≤ 257 then 3892 else 7752)) else
            (if a ≤ 260 then (if a ≤ 259 then 3862 else 3847) else (if a ≤ 261 then 3832 else 3817))))) else
      (if a ≤ 281 then
        (if a ≤ 272 then
          (if a ≤ 267 then
            (if a ≤ 265 then (if a ≤ 264 then (if a ≤ 263 then 3803 else 7955) else 3774) else (if a ≤ 266 then 7519 else 3746)) else
            (if a ≤ 270 then (if a ≤ 269 then (if a ≤ 268 then 3732 else 3718) else 7496) else (if a ≤ 271 then 3691 else 3677))) else
          (if a ≤ 277 then
            (if a ≤ 275 then (if a ≤ 274 then (if a ≤ 273 then 5495 else 3650) else 3637) else (if a ≤ 276 then 7247 else 3611)) else
            (if a ≤ 279 then (if a ≤ 278 then 3598 else 3585) else (if a ≤ 280 then 7143 else 3559)))) else
        (if a ≤ 290 then
          (if a ≤ 286 then
            (if a ≤ 284 then (if a ≤ 283 then (if a ≤ 282 then 5320 else 3534) else 3522) else (if a ≤ 285 then 3509 else 6994)) else
            (if a ≤ 288 then (if a ≤ 287 then 3485 else 6945) else (if a ≤ 289 then 3461 else 3449))) else
          (if a ≤ 295 then
            (if a ≤ 293 then (if a ≤ 292 then (if a ≤ 291 then 3437 else 3425) else 3413) else (if a ≤ 294 then 3402 else 3390)) else
            (if a ≤ 297 then (if a ≤ 296 then 3379 else 3368) else (if a ≤ 298 then 3356 else 3345))))))))
private theorem cert293 : BlockCertificate 293 299 1000000 weight293 := by decide +kernel
private theorem range293 : CheckedRange 293 299 := checked_range_of_weights weight293 cert293

theorem window_279_299 : CheckedRange 279 299 :=
  (adjacent_ranges range279 (adjacent_ranges range286 range293))

end Erdos542Packing
