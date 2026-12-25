import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## SinkCL: state=71 inputs=2 step=75 schedule=["testbench(SinkCL.recv)"] -/
def SinkCL_leaves : List Leaf := [
  ⟨0, "req.valid", .pendingSlot, none⟩,
  ⟨1, "req.consumed", .pendingSlot, none⟩,
  ⟨2, "req.payload", .state, none⟩,
  ⟨3, "ready", .state, none⟩,
  ⟨4, "count", .state, none⟩,
  ⟨5, "last", .state, none⟩,
  ⟨6, "sum", .state, none⟩,
  ⟨7, "log[0]", .state, none⟩,
  ⟨8, "log[1]", .state, none⟩,
  ⟨9, "log[2]", .state, none⟩,
  ⟨10, "log[3]", .state, none⟩,
  ⟨11, "log[4]", .state, none⟩,
  ⟨12, "log[5]", .state, none⟩,
  ⟨13, "log[6]", .state, none⟩,
  ⟨14, "log[7]", .state, none⟩,
  ⟨15, "log[8]", .state, none⟩,
  ⟨16, "log[9]", .state, none⟩,
  ⟨17, "log[10]", .state, none⟩,
  ⟨18, "log[11]", .state, none⟩,
  ⟨19, "log[12]", .state, none⟩,
  ⟨20, "log[13]", .state, none⟩,
  ⟨21, "log[14]", .state, none⟩,
  ⟨22, "log[15]", .state, none⟩,
  ⟨23, "log[16]", .state, none⟩,
  ⟨24, "log[17]", .state, none⟩,
  ⟨25, "log[18]", .state, none⟩,
  ⟨26, "log[19]", .state, none⟩,
  ⟨27, "log[20]", .state, none⟩,
  ⟨28, "log[21]", .state, none⟩,
  ⟨29, "log[22]", .state, none⟩,
  ⟨30, "log[23]", .state, none⟩,
  ⟨31, "log[24]", .state, none⟩,
  ⟨32, "log[25]", .state, none⟩,
  ⟨33, "log[26]", .state, none⟩,
  ⟨34, "log[27]", .state, none⟩,
  ⟨35, "log[28]", .state, none⟩,
  ⟨36, "log[29]", .state, none⟩,
  ⟨37, "log[30]", .state, none⟩,
  ⟨38, "log[31]", .state, none⟩,
  ⟨39, "log[32]", .state, none⟩,
  ⟨40, "log[33]", .state, none⟩,
  ⟨41, "log[34]", .state, none⟩,
  ⟨42, "log[35]", .state, none⟩,
  ⟨43, "log[36]", .state, none⟩,
  ⟨44, "log[37]", .state, none⟩,
  ⟨45, "log[38]", .state, none⟩,
  ⟨46, "log[39]", .state, none⟩,
  ⟨47, "log[40]", .state, none⟩,
  ⟨48, "log[41]", .state, none⟩,
  ⟨49, "log[42]", .state, none⟩,
  ⟨50, "log[43]", .state, none⟩,
  ⟨51, "log[44]", .state, none⟩,
  ⟨52, "log[45]", .state, none⟩,
  ⟨53, "log[46]", .state, none⟩,
  ⟨54, "log[47]", .state, none⟩,
  ⟨55, "log[48]", .state, none⟩,
  ⟨56, "log[49]", .state, none⟩,
  ⟨57, "log[50]", .state, none⟩,
  ⟨58, "log[51]", .state, none⟩,
  ⟨59, "log[52]", .state, none⟩,
  ⟨60, "log[53]", .state, none⟩,
  ⟨61, "log[54]", .state, none⟩,
  ⟨62, "log[55]", .state, none⟩,
  ⟨63, "log[56]", .state, none⟩,
  ⟨64, "log[57]", .state, none⟩,
  ⟨65, "log[58]", .state, none⟩,
  ⟨66, "log[59]", .state, none⟩,
  ⟨67, "log[60]", .state, none⟩,
  ⟨68, "log[61]", .state, none⟩,
  ⟨69, "log[62]", .state, none⟩,
  ⟨70, "log[63]", .state, none⟩,
]
def SinkCL_actions : List String := ["testbench(SinkCL.recv)"]
def SinkCL_edges : List Edge := []
def SinkCL_order : List Nat := [0]
def SinkCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, (if true then 1 else 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def SinkCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def SinkCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x73 := (if (env[0]! != 0) then true else (env[1]! != 0))
  let x74 := (env[2]! % 18446744073709551616)
  let x75 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 0)) then x74 else (env[7]! % 18446744073709551616))
  let x76 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 1)) then x74 else (env[8]! % 18446744073709551616))
  let x77 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 2)) then x74 else (env[9]! % 18446744073709551616))
  let x78 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 3)) then x74 else (env[10]! % 18446744073709551616))
  let x79 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 4)) then x74 else (env[11]! % 18446744073709551616))
  let x80 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 5)) then x74 else (env[12]! % 18446744073709551616))
  let x81 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 6)) then x74 else (env[13]! % 18446744073709551616))
  let x82 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 7)) then x74 else (env[14]! % 18446744073709551616))
  let x83 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 8)) then x74 else (env[15]! % 18446744073709551616))
  let x84 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 9)) then x74 else (env[16]! % 18446744073709551616))
  let x85 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 10)) then x74 else (env[17]! % 18446744073709551616))
  let x86 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 11)) then x74 else (env[18]! % 18446744073709551616))
  let x87 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 12)) then x74 else (env[19]! % 18446744073709551616))
  let x88 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 13)) then x74 else (env[20]! % 18446744073709551616))
  let x89 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 14)) then x74 else (env[21]! % 18446744073709551616))
  let x90 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 15)) then x74 else (env[22]! % 18446744073709551616))
  let x91 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 16)) then x74 else (env[23]! % 18446744073709551616))
  let x92 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 17)) then x74 else (env[24]! % 18446744073709551616))
  let x93 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 18)) then x74 else (env[25]! % 18446744073709551616))
  let x94 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 19)) then x74 else (env[26]! % 18446744073709551616))
  let x95 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 20)) then x74 else (env[27]! % 18446744073709551616))
  let x96 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 21)) then x74 else (env[28]! % 18446744073709551616))
  let x97 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 22)) then x74 else (env[29]! % 18446744073709551616))
  let x98 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 23)) then x74 else (env[30]! % 18446744073709551616))
  let x99 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 24)) then x74 else (env[31]! % 18446744073709551616))
  let x100 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 25)) then x74 else (env[32]! % 18446744073709551616))
  let x101 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 26)) then x74 else (env[33]! % 18446744073709551616))
  let x102 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 27)) then x74 else (env[34]! % 18446744073709551616))
  let x103 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 28)) then x74 else (env[35]! % 18446744073709551616))
  let x104 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 29)) then x74 else (env[36]! % 18446744073709551616))
  let x105 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 30)) then x74 else (env[37]! % 18446744073709551616))
  let x106 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 31)) then x74 else (env[38]! % 18446744073709551616))
  let x107 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 32)) then x74 else (env[39]! % 18446744073709551616))
  let x108 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 33)) then x74 else (env[40]! % 18446744073709551616))
  let x109 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 34)) then x74 else (env[41]! % 18446744073709551616))
  let x110 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 35)) then x74 else (env[42]! % 18446744073709551616))
  let x111 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 36)) then x74 else (env[43]! % 18446744073709551616))
  let x112 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 37)) then x74 else (env[44]! % 18446744073709551616))
  let x113 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 38)) then x74 else (env[45]! % 18446744073709551616))
  let x114 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 39)) then x74 else (env[46]! % 18446744073709551616))
  let x115 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 40)) then x74 else (env[47]! % 18446744073709551616))
  let x116 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 41)) then x74 else (env[48]! % 18446744073709551616))
  let x117 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 42)) then x74 else (env[49]! % 18446744073709551616))
  let x118 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 43)) then x74 else (env[50]! % 18446744073709551616))
  let x119 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 44)) then x74 else (env[51]! % 18446744073709551616))
  let x120 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 45)) then x74 else (env[52]! % 18446744073709551616))
  let x121 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 46)) then x74 else (env[53]! % 18446744073709551616))
  let x122 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 47)) then x74 else (env[54]! % 18446744073709551616))
  let x123 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 48)) then x74 else (env[55]! % 18446744073709551616))
  let x124 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 49)) then x74 else (env[56]! % 18446744073709551616))
  let x125 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 50)) then x74 else (env[57]! % 18446744073709551616))
  let x126 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 51)) then x74 else (env[58]! % 18446744073709551616))
  let x127 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 52)) then x74 else (env[59]! % 18446744073709551616))
  let x128 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 53)) then x74 else (env[60]! % 18446744073709551616))
  let x129 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 54)) then x74 else (env[61]! % 18446744073709551616))
  let x130 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 55)) then x74 else (env[62]! % 18446744073709551616))
  let x131 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 56)) then x74 else (env[63]! % 18446744073709551616))
  let x132 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 57)) then x74 else (env[64]! % 18446744073709551616))
  let x133 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 58)) then x74 else (env[65]! % 18446744073709551616))
  let x134 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 59)) then x74 else (env[66]! % 18446744073709551616))
  let x135 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 60)) then x74 else (env[67]! % 18446744073709551616))
  let x136 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 61)) then x74 else (env[68]! % 18446744073709551616))
  env |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116 |>.push x117 |>.push x118 |>.push x119 |>.push x120 |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126 |>.push x127 |>.push x128 |>.push x129 |>.push x130 |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136
private def SinkCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x137 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 62)) then (env[74]! % 18446744073709551616) else (env[69]! % 18446744073709551616))
  let x138 := (if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) == 63)) then (env[74]! % 18446744073709551616) else (env[70]! % 18446744073709551616))
  let x139 := (if (env[0]! != 0) then (((env[4]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[4]! % 18446744073709551616))
  let x140 := (if (env[0]! != 0) then (env[74]! % 18446744073709551616) else (env[5]! % 18446744073709551616))
  let x141 := (if (env[0]! != 0) then (((env[6]! % 18446744073709551616) + (env[74]! % 18446744073709551616)) % 18446744073709551616) else (env[6]! % 18446744073709551616))
  let x142 := (if (env[73]! != 0) then false else (env[0]! != 0))
  let x143 := (if (env[73]! != 0) then false else (env[73]! != 0))
  let x144 := (env[72]! % 18446744073709551616)
  let x145 := (if (env[71]! != 0) then true else x142)
  let x146 := (if (env[71]! != 0) then false else x143)
  let x147 := (if (env[71]! != 0) then x144 else (env[2]! % 18446744073709551616))
  env |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0) |>.push x144 |>.push (if x145 then 1 else 0) |>.push (if x146 then 1 else 0) |>.push x147
def SinkCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := SinkCL_cse env
  let env := SinkCL_chunk0 env cseEnv
  let env := SinkCL_chunk1 env cseEnv
  ([(if (env[145]! != 0) then 1 else 0), (if (env[146]! != 0) then 1 else 0), (env[147]! % 18446744073709551616), (if (env[3]! != 0) then 1 else 0), (env[139]! % 18446744073709551616), (env[140]! % 18446744073709551616), (env[141]! % 18446744073709551616), (env[75]! % 18446744073709551616), (env[76]! % 18446744073709551616), (env[77]! % 18446744073709551616), (env[78]! % 18446744073709551616), (env[79]! % 18446744073709551616), (env[80]! % 18446744073709551616), (env[81]! % 18446744073709551616), (env[82]! % 18446744073709551616), (env[83]! % 18446744073709551616), (env[84]! % 18446744073709551616), (env[85]! % 18446744073709551616), (env[86]! % 18446744073709551616), (env[87]! % 18446744073709551616), (env[88]! % 18446744073709551616), (env[89]! % 18446744073709551616), (env[90]! % 18446744073709551616), (env[91]! % 18446744073709551616), (env[92]! % 18446744073709551616), (env[93]! % 18446744073709551616), (env[94]! % 18446744073709551616), (env[95]! % 18446744073709551616), (env[96]! % 18446744073709551616), (env[97]! % 18446744073709551616), (env[98]! % 18446744073709551616), (env[99]! % 18446744073709551616), (env[100]! % 18446744073709551616), (env[101]! % 18446744073709551616), (env[102]! % 18446744073709551616), (env[103]! % 18446744073709551616), (env[104]! % 18446744073709551616), (env[105]! % 18446744073709551616), (env[106]! % 18446744073709551616), (env[107]! % 18446744073709551616), (env[108]! % 18446744073709551616), (env[109]! % 18446744073709551616), (env[110]! % 18446744073709551616), (env[111]! % 18446744073709551616), (env[112]! % 18446744073709551616), (env[113]! % 18446744073709551616), (env[114]! % 18446744073709551616), (env[115]! % 18446744073709551616), (env[116]! % 18446744073709551616), (env[117]! % 18446744073709551616), (env[118]! % 18446744073709551616), (env[119]! % 18446744073709551616), (env[120]! % 18446744073709551616), (env[121]! % 18446744073709551616), (env[122]! % 18446744073709551616), (env[123]! % 18446744073709551616), (env[124]! % 18446744073709551616), (env[125]! % 18446744073709551616), (env[126]! % 18446744073709551616), (env[127]! % 18446744073709551616), (env[128]! % 18446744073709551616), (env[129]! % 18446744073709551616), (env[130]! % 18446744073709551616), (env[131]! % 18446744073709551616), (env[132]! % 18446744073709551616), (env[133]! % 18446744073709551616), (env[134]! % 18446744073709551616), (env[135]! % 18446744073709551616), (env[136]! % 18446744073709551616), (env[137]! % 18446744073709551616), (env[138]! % 18446744073709551616)], [], [(if ((env[0]! != 0) && ((env[4]! % 18446744073709551616) >= 64)) then 1 else 0), (if (((env[0]! != 0) && ((((env[4]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[4]! % 18446744073709551616))) || ((env[0]! != 0) && ((((env[6]! % 18446744073709551616) + (env[74]! % 18446744073709551616)) % 18446744073709551616) < (env[6]! % 18446744073709551616)))) then 1 else 0), (if (((env[0]! != 0) && ((!(env[0]! != 0)) || (env[1]! != 0))) || ((env[71]! != 0) && (env[142]! != 0) && (!(env[143]! != 0)))) then 1 else 0)], (((!(env[71]! != 0)) || ((env[3]! != 0) && ((env[139]! % 18446744073709551616) < 64) && ((!(env[142]! != 0)) || (env[143]! != 0))))))
private def SinkCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x73 := (if (reads[0]! != 0) then true else (reads[1]! != 0))
  let x74 := (reads[2]! % 18446744073709551616)
  let x75 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 0)) then x74 else (reads[6]! % 18446744073709551616))
  let x76 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 1)) then x74 else (reads[7]! % 18446744073709551616))
  let x77 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 2)) then x74 else (reads[8]! % 18446744073709551616))
  let x78 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 3)) then x74 else (reads[9]! % 18446744073709551616))
  let x79 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 4)) then x74 else (reads[10]! % 18446744073709551616))
  let x80 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 5)) then x74 else (reads[11]! % 18446744073709551616))
  let x81 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 6)) then x74 else (reads[12]! % 18446744073709551616))
  let x82 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 7)) then x74 else (reads[13]! % 18446744073709551616))
  let x83 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 8)) then x74 else (reads[14]! % 18446744073709551616))
  let x84 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 9)) then x74 else (reads[15]! % 18446744073709551616))
  let x85 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 10)) then x74 else (reads[16]! % 18446744073709551616))
  let x86 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 11)) then x74 else (reads[17]! % 18446744073709551616))
  let x87 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 12)) then x74 else (reads[18]! % 18446744073709551616))
  let x88 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 13)) then x74 else (reads[19]! % 18446744073709551616))
  let x89 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 14)) then x74 else (reads[20]! % 18446744073709551616))
  let x90 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 15)) then x74 else (reads[21]! % 18446744073709551616))
  let x91 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 16)) then x74 else (reads[22]! % 18446744073709551616))
  let x92 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 17)) then x74 else (reads[23]! % 18446744073709551616))
  let x93 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 18)) then x74 else (reads[24]! % 18446744073709551616))
  let x94 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 19)) then x74 else (reads[25]! % 18446744073709551616))
  let x95 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 20)) then x74 else (reads[26]! % 18446744073709551616))
  let x96 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 21)) then x74 else (reads[27]! % 18446744073709551616))
  let x97 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 22)) then x74 else (reads[28]! % 18446744073709551616))
  let x98 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 23)) then x74 else (reads[29]! % 18446744073709551616))
  let x99 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 24)) then x74 else (reads[30]! % 18446744073709551616))
  let x100 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 25)) then x74 else (reads[31]! % 18446744073709551616))
  let x101 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 26)) then x74 else (reads[32]! % 18446744073709551616))
  let x102 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 27)) then x74 else (reads[33]! % 18446744073709551616))
  let x103 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 28)) then x74 else (reads[34]! % 18446744073709551616))
  let x104 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 29)) then x74 else (reads[35]! % 18446744073709551616))
  let x105 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 30)) then x74 else (reads[36]! % 18446744073709551616))
  let x106 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 31)) then x74 else (reads[37]! % 18446744073709551616))
  let x107 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 32)) then x74 else (reads[38]! % 18446744073709551616))
  let x108 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 33)) then x74 else (reads[39]! % 18446744073709551616))
  let x109 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 34)) then x74 else (reads[40]! % 18446744073709551616))
  let x110 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 35)) then x74 else (reads[41]! % 18446744073709551616))
  let x111 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 36)) then x74 else (reads[42]! % 18446744073709551616))
  let x112 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 37)) then x74 else (reads[43]! % 18446744073709551616))
  let x113 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 38)) then x74 else (reads[44]! % 18446744073709551616))
  let x114 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 39)) then x74 else (reads[45]! % 18446744073709551616))
  let x115 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 40)) then x74 else (reads[46]! % 18446744073709551616))
  let x116 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 41)) then x74 else (reads[47]! % 18446744073709551616))
  let x117 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 42)) then x74 else (reads[48]! % 18446744073709551616))
  let x118 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 43)) then x74 else (reads[49]! % 18446744073709551616))
  let x119 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 44)) then x74 else (reads[50]! % 18446744073709551616))
  let x120 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 45)) then x74 else (reads[51]! % 18446744073709551616))
  env |>.push (if x73 then 1 else 0) |>.push x74 |>.push x75 |>.push x76 |>.push x77 |>.push x78 |>.push x79 |>.push x80 |>.push x81 |>.push x82 |>.push x83 |>.push x84 |>.push x85 |>.push x86 |>.push x87 |>.push x88 |>.push x89 |>.push x90 |>.push x91 |>.push x92 |>.push x93 |>.push x94 |>.push x95 |>.push x96 |>.push x97 |>.push x98 |>.push x99 |>.push x100 |>.push x101 |>.push x102 |>.push x103 |>.push x104 |>.push x105 |>.push x106 |>.push x107 |>.push x108 |>.push x109 |>.push x110 |>.push x111 |>.push x112 |>.push x113 |>.push x114 |>.push x115 |>.push x116 |>.push x117 |>.push x118 |>.push x119 |>.push x120
private def SinkCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x121 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 46)) then (env[1]! % 18446744073709551616) else (reads[52]! % 18446744073709551616))
  let x122 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 47)) then (env[1]! % 18446744073709551616) else (reads[53]! % 18446744073709551616))
  let x123 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 48)) then (env[1]! % 18446744073709551616) else (reads[54]! % 18446744073709551616))
  let x124 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 49)) then (env[1]! % 18446744073709551616) else (reads[55]! % 18446744073709551616))
  let x125 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 50)) then (env[1]! % 18446744073709551616) else (reads[56]! % 18446744073709551616))
  let x126 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 51)) then (env[1]! % 18446744073709551616) else (reads[57]! % 18446744073709551616))
  let x127 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 52)) then (env[1]! % 18446744073709551616) else (reads[58]! % 18446744073709551616))
  let x128 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 53)) then (env[1]! % 18446744073709551616) else (reads[59]! % 18446744073709551616))
  let x129 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 54)) then (env[1]! % 18446744073709551616) else (reads[60]! % 18446744073709551616))
  let x130 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 55)) then (env[1]! % 18446744073709551616) else (reads[61]! % 18446744073709551616))
  let x131 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 56)) then (env[1]! % 18446744073709551616) else (reads[62]! % 18446744073709551616))
  let x132 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 57)) then (env[1]! % 18446744073709551616) else (reads[63]! % 18446744073709551616))
  let x133 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 58)) then (env[1]! % 18446744073709551616) else (reads[64]! % 18446744073709551616))
  let x134 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 59)) then (env[1]! % 18446744073709551616) else (reads[65]! % 18446744073709551616))
  let x135 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 60)) then (env[1]! % 18446744073709551616) else (reads[66]! % 18446744073709551616))
  let x136 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 61)) then (env[1]! % 18446744073709551616) else (reads[67]! % 18446744073709551616))
  let x137 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 62)) then (env[1]! % 18446744073709551616) else (reads[68]! % 18446744073709551616))
  let x138 := (if ((reads[0]! != 0) && ((reads[3]! % 18446744073709551616) == 63)) then (env[1]! % 18446744073709551616) else (reads[69]! % 18446744073709551616))
  let x139 := (if (reads[0]! != 0) then (((reads[3]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[3]! % 18446744073709551616))
  let x140 := (if (reads[0]! != 0) then (env[1]! % 18446744073709551616) else (reads[4]! % 18446744073709551616))
  let x141 := (if (reads[0]! != 0) then (((reads[5]! % 18446744073709551616) + (env[1]! % 18446744073709551616)) % 18446744073709551616) else (reads[5]! % 18446744073709551616))
  let x142 := (if (env[0]! != 0) then false else (reads[0]! != 0))
  let x143 := (if (env[0]! != 0) then false else (env[0]! != 0))
  env |>.push x121 |>.push x122 |>.push x123 |>.push x124 |>.push x125 |>.push x126 |>.push x127 |>.push x128 |>.push x129 |>.push x130 |>.push x131 |>.push x132 |>.push x133 |>.push x134 |>.push x135 |>.push x136 |>.push x137 |>.push x138 |>.push x139 |>.push x140 |>.push x141 |>.push (if x142 then 1 else 0) |>.push (if x143 then 1 else 0)
def SinkCL_commitBody : ActionBody where
  name := "SinkCL.commit"
  reads := [0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70]
  writes := [0, 1, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70]
  runReads := (fun reads =>
    let env := SinkCL_commitBody_chunk0 reads #[]
    let env := SinkCL_commitBody_chunk1 reads env
    [(if (env[69]! != 0) then 1 else 0), (if (env[70]! != 0) then 1 else 0), (env[66]! % 18446744073709551616), (env[67]! % 18446744073709551616), (env[68]! % 18446744073709551616), (env[2]! % 18446744073709551616), (env[3]! % 18446744073709551616), (env[4]! % 18446744073709551616), (env[5]! % 18446744073709551616), (env[6]! % 18446744073709551616), (env[7]! % 18446744073709551616), (env[8]! % 18446744073709551616), (env[9]! % 18446744073709551616), (env[10]! % 18446744073709551616), (env[11]! % 18446744073709551616), (env[12]! % 18446744073709551616), (env[13]! % 18446744073709551616), (env[14]! % 18446744073709551616), (env[15]! % 18446744073709551616), (env[16]! % 18446744073709551616), (env[17]! % 18446744073709551616), (env[18]! % 18446744073709551616), (env[19]! % 18446744073709551616), (env[20]! % 18446744073709551616), (env[21]! % 18446744073709551616), (env[22]! % 18446744073709551616), (env[23]! % 18446744073709551616), (env[24]! % 18446744073709551616), (env[25]! % 18446744073709551616), (env[26]! % 18446744073709551616), (env[27]! % 18446744073709551616), (env[28]! % 18446744073709551616), (env[29]! % 18446744073709551616), (env[30]! % 18446744073709551616), (env[31]! % 18446744073709551616), (env[32]! % 18446744073709551616), (env[33]! % 18446744073709551616), (env[34]! % 18446744073709551616), (env[35]! % 18446744073709551616), (env[36]! % 18446744073709551616), (env[37]! % 18446744073709551616), (env[38]! % 18446744073709551616), (env[39]! % 18446744073709551616), (env[40]! % 18446744073709551616), (env[41]! % 18446744073709551616), (env[42]! % 18446744073709551616), (env[43]! % 18446744073709551616), (env[44]! % 18446744073709551616), (env[45]! % 18446744073709551616), (env[46]! % 18446744073709551616), (env[47]! % 18446744073709551616), (env[48]! % 18446744073709551616), (env[49]! % 18446744073709551616), (env[50]! % 18446744073709551616), (env[51]! % 18446744073709551616), (env[52]! % 18446744073709551616), (env[53]! % 18446744073709551616), (env[54]! % 18446744073709551616), (env[55]! % 18446744073709551616), (env[56]! % 18446744073709551616), (env[57]! % 18446744073709551616), (env[58]! % 18446744073709551616), (env[59]! % 18446744073709551616), (env[60]! % 18446744073709551616), (env[61]! % 18446744073709551616), (env[62]! % 18446744073709551616), (env[63]! % 18446744073709551616), (env[64]! % 18446744073709551616), (env[65]! % 18446744073709551616)])
def SinkCL_actionBodies : List ActionBody := [
  { name := "testbench(SinkCL.recv)",
    reads := [0, 1, 2, 71, 72],
    writes := [0, 1, 2],
    runReads := (fun reads =>
    let x144 := (reads[4]! % 18446744073709551616)
    let x145 := (if (reads[3]! != 0) then true else (reads[0]! != 0))
    let x146 := (if (reads[3]! != 0) then false else (reads[1]! != 0))
    let x147 := (if (reads[3]! != 0) then x144 else (reads[2]! % 18446744073709551616))
    [(if x145 then 1 else 0), (if x146 then 1 else 0), x147]) },
]
def SinkCL_summaries : List (String × Summary) :=
  SinkCL_actionBodies.map fun b => (b.name, b.summary)
def SinkCL_edgeComplete : Bool :=
  edgeCompleteBool SinkCL_actionBodies SinkCL_edges
theorem SinkCL_edgeComplete_true : SinkCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem SinkCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (SinkCL_actionBodies.map ActionBody.toAction) SinkCL_edges o₁)
    (h₂ : isLinearExtension (SinkCL_actionBodies.map ActionBody.toAction) SinkCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match SinkCL_commitBody.toAction.run s with | .ok s' => execSchedule (SinkCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match SinkCL_commitBody.toAction.run s with | .ok s' => execSchedule (SinkCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant SinkCL_commitBody SinkCL_actionBodies SinkCL_edges SinkCL_edgeComplete_true h₁ h₂ s
def comp_SinkCL : CorpusComp where
  name := "SinkCL"
  init := SinkCL_init
  step := SinkCL_step
  stateNames := ["req.valid", "req.consumed", "req.payload", "ready", "count", "last", "sum", "log[0]", "log[1]", "log[2]", "log[3]", "log[4]", "log[5]", "log[6]", "log[7]", "log[8]", "log[9]", "log[10]", "log[11]", "log[12]", "log[13]", "log[14]", "log[15]", "log[16]", "log[17]", "log[18]", "log[19]", "log[20]", "log[21]", "log[22]", "log[23]", "log[24]", "log[25]", "log[26]", "log[27]", "log[28]", "log[29]", "log[30]", "log[31]", "log[32]", "log[33]", "log[34]", "log[35]", "log[36]", "log[37]", "log[38]", "log[39]", "log[40]", "log[41]", "log[42]", "log[43]", "log[44]", "log[45]", "log[46]", "log[47]", "log[48]", "log[49]", "log[50]", "log[51]", "log[52]", "log[53]", "log[54]", "log[55]", "log[56]", "log[57]", "log[58]", "log[59]", "log[60]", "log[61]", "log[62]", "log[63]"]
  inputNames := ["recv_called", "recv_arg0"]
  outputNames := []
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := SinkCL_leaves
  summaries := SinkCL_summaries
  actions := SinkCL_actions
  edges := SinkCL_edges
  order := SinkCL_order
  commitBody := SinkCL_commitBody
  actionBodies := SinkCL_actionBodies
  extSize := 73
  scheduleTabled := none

end RatchetFormalLean.Corpus
