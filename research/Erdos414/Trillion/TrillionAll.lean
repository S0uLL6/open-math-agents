module
public import TrillionRoutes09
public import TrillionBlock00
public import TrillionBlock01
public import TrillionBlock02
public import TrillionBlock03
public import TrillionBlock04
public import TrillionBlock05
public import TrillionBlock06
public import TrillionBlock07
public import TrillionBlock08
public import TrillionBlock09
public import TrillionBlock10
public import TrillionBlock11
public import TrillionBlock12
public import TrillionBlock13
public import TrillionBlock14
public import TrillionBlock15
public import TrillionBlock16
public import TrillionBlock17
public import TrillionBlock18
public import TrillionBlock19
public import TrillionBlock20
public import TrillionBlock21
public import TrillionBlock22
public import TrillionBlock23
public import TrillionBlock24
public import TrillionBlock25
public import TrillionBlock26
public import TrillionBlock27
public import TrillionBlock28
public import TrillionBlock29
public import TrillionBlock30
public import TrillionBlock31
public import TrillionBlock32
public import TrillionBlock33
public import TrillionBlock34
public import TrillionBlock35
public import TrillionBlock36
public import TrillionBlock37
public import TrillionBlock38
public import TrillionBlock39
public import TrillionBlock40
public import TrillionBlock41
public import TrillionBlock42
public import TrillionBlock43
public import TrillionBlock44
public import TrillionBlock45
public import TrillionBlock46
public import TrillionBlock47
public import TrillionBlock48
public import TrillionBlock49
public import TrillionBlock50

public section

open Function

namespace Erdos414.OrbitWidth.Trillion

set_option maxRecDepth 16000

private theorem window_blocks : Blocks 0 51 :=
  (.cons block00
  (.cons block01
  (.cons block02
  (.cons block03
  (.cons block04
  (.cons block05
  (.cons block06
  (.cons block07
  (.cons block08
  (.cons block09
  (.cons block10
  (.cons block11
  (.cons block12
  (.cons block13
  (.cons block14
  (.cons block15
  (.cons block16
  (.cons block17
  (.cons block18
  (.cons block19
  (.cons block20
  (.cons block21
  (.cons block22
  (.cons block23
  (.cons block24
  (.cons block25
  (.cons block26
  (.cons block27
  (.cons block28
  (.cons block29
  (.cons block30
  (.cons block31
  (.cons block32
  (.cons block33
  (.cons block34
  (.cons block35
  (.cons block36
  (.cons block37
  (.cons block38
  (.cons block39
  (.cons block40
  (.cons block41
  (.cons block42
  (.cons block43
  (.cons block44
  (.cons block45
  (.cons block46
  (.cons block47
  (.cons block48
  (.cons block49
  (.cons block50
  .nil)))))))))))))))))))))))))))))))))))))))))))))))))))

private theorem exceptional_offsets : SafeList exceptions :=
  (.cons safe0
  (.cons safe1
  (.cons safe2
  (.cons safe3
  (.cons safe4
  (.cons safe5
  (.cons safe6
  (.cons safe7
  (.cons safe8
  (.cons safe9
  (.cons safe10
  (.cons safe11
  (.cons safe12
  (.cons safe13
  (.cons safe14
  (.cons safe15
  (.cons safe16
  (.cons safe17
  (.cons safe18
  (.cons safe19
  (.cons safe20
  (.cons safe21
  (.cons safe22
  (.cons safe23
  (.cons safe24
  (.cons safe25
  (.cons safe26
  (.cons safe27
  (.cons safe28
  (.cons safe29
  (.cons safe30
  (.cons safe31
  (.cons safe32
  (.cons safe33
  (.cons safe34
  (.cons safe35
  (.cons safe36
  (.cons safe37
  (.cons safe38
  (.cons safe39
  (.cons safe40
  (.cons safe41
  (.cons safe42
  (.cons safe43
  (.cons safe44
  (.cons safe45
  (.cons safe46
  (.cons safe47
  (.cons safe48
  (.cons safe49
  (.cons safe50
  (.cons safe51
  (.cons safe52
  (.cons safe53
  (.cons safe54
  (.cons safe55
  (.cons safe56
  (.cons safe57
  (.cons safe58
  (.cons safe59
  (.cons safe60
  (.cons safe61
  (.cons safe62
  (.cons safe63
  (.cons safe64
  (.cons safe65
  (.cons safe66
  (.cons safe67
  (.cons safe68
  (.cons safe69
  (.cons safe70
  (.cons safe71
  (.cons safe72
  (.cons safe73
  (.cons safe74
  (.cons safe75
  (.cons safe76
  (.cons safe77
  (.cons safe78
  (.cons safe79
  (.cons safe80
  (.cons safe81
  (.cons safe82
  (.cons safe83
  (.cons safe84
  (.cons safe85
  (.cons safe86
  (.cons safe87
  (.cons safe88
  (.cons safe89
  (.cons safe90
  (.cons safe91
  (.cons safe92
  (.cons safe93
  (.cons safe94
  (.cons safe95
  (.cons safe96
  (.cons safe97
  (.cons safe98
  (.cons safe99
  (.cons safe100
  (.cons safe101
  (.cons safe102
  (.cons safe103
  (.cons safe104
  (.cons safe105
  (.cons safe106
  (.cons safe107
  (.cons safe108
  (.cons safe109
  (.cons safe110
  (.cons safe111
  (.cons safe112
  (.cons safe113
  (.cons safe114
  (.cons safe115
  (.cons safe116
  (.cons safe117
  (.cons safe118
  (.cons safe119
  (.cons safe120
  (.cons safe121
  (.cons safe122
  (.cons safe123
  (.cons safe124
  (.cons safe125
  (.cons safe126
  (.cons safe127
  (.cons safe129
  (.cons safe132
  (.cons safe133
  (.cons safe135
  (.cons safe137
  (.cons safe138
  (.cons safe139
  (.cons safe141
  (.cons safe143
  (.cons safe144
  (.cons safe145
  (.cons safe147
  (.cons safe149
  (.cons safe150
  (.cons safe153
  (.cons safe155
  (.cons safe156
  (.cons safe157
  (.cons safe159
  (.cons safe161
  (.cons safe162
  (.cons safe163
  (.cons safe165
  (.cons safe167
  (.cons safe169
  (.cons safe170
  (.cons safe171
  (.cons safe173
  (.cons safe175
  (.cons safe177
  (.cons safe178
  (.cons safe179
  (.cons safe180
  (.cons safe181
  (.cons safe183
  (.cons safe185
  (.cons safe189
  (.cons safe190
  (.cons safe192
  (.cons safe193
  (.cons safe195
  (.cons safe197
  (.cons safe199
  (.cons safe201
  (.cons safe203
  (.cons safe205
  (.cons safe206
  (.cons safe207
  (.cons safe210
  (.cons safe213
  (.cons safe215
  (.cons safe219
  (.cons safe220
  (.cons safe221
  (.cons safe225
  (.cons safe229
  (.cons safe231
  (.cons safe234
  (.cons safe235
  (.cons safe237
  (.cons safe239
  (.cons safe240
  (.cons safe241
  (.cons safe243
  (.cons safe245
  (.cons safe247
  (.cons safe249
  (.cons safe253
  (.cons safe255
  (.cons safe258
  (.cons safe261
  (.cons safe265
  (.cons safe269
  (.cons safe270
  (.cons safe273
  (.cons safe279
  (.cons safe285
  (.cons safe291
  (.cons safe295
  (.cons safe297
  (.cons safe301
  (.cons safe305
  (.cons safe309
  (.cons safe315
  (.cons safe317
  (.cons safe321
  (.cons safe325
  (.cons safe333
  (.cons safe339
  (.cons safe345
  (.cons safe349
  (.cons safe351
  (.cons safe357
  (.cons safe360
  (.cons safe365
  (.cons safe369
  (.cons safe375
  (.cons safe381
  (.cons safe405
  (.cons safe413
  (.cons safe423
  (.cons safe429
  (.cons safe435
  (.cons safe437
  (.cons safe441
  (.cons safe445
  (.cons safe453
  (.cons safe465
  (.cons safe477
  (.cons safe485
  (.cons safe489
  (.cons safe495
  (.cons safe501
  (.cons safe507
  (.cons safe513
  (.cons safe525
  (.cons safe549
  (.cons safe555
  (.cons safe573
  (.cons safe585
  (.cons safe621
  (.cons safe633
  (.cons safe645
  (.cons safe675
  (.cons safe705
  (.cons safe717
  (.cons safe753
  (.cons safe765
  (.cons safe885
  (.cons safe1053
  (.cons safe1305
  .nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Every positive start at most 1,000,850,180,445 reaches the same explicit vertex. -/
theorem trillion_common_vertex (a : ℕ) (positive : 0<a) (bound : a≤1000850180445) :
    ∃ i : ℕ, step^[i] a = 1000850181702 :=
  global_of_checks window_blocks exceptional_offsets a positive bound

/-- The orbit of each of these starts meets that of 1 at the displayed vertex. -/
theorem trillion_meets_one (a : ℕ) (positive : 0<a) (bound : a≤1000850180445) :
    ∃ i j : ℕ, step^[i] a = 1000850181702 ∧ step^[j] 1 = 1000850181702 := by
  obtain ⟨i, hi⟩ := trillion_common_vertex a positive bound
  obtain ⟨j, hj⟩ := trillion_common_vertex 1 (by decide) (by decide)
  exact ⟨i,j,hi,hj⟩

#print axioms trillion_common_vertex
#print axioms trillion_meets_one

end Erdos414.OrbitWidth.Trillion
