import RatchetFormalLean.CorpusCommon

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
namespace RatchetFormalLean.Corpus

open RatchetFormalLean.Cl
open RatchetFormalLean.Schedule

/-! ## RetireSinkCL: state=135 inputs=5 step=144 schedule=["testbench(RetireSinkCL.recv)", "testbench(RetireSinkCL.retired_count)"] -/
def RetireSinkCL_leaves : List Leaf := [
  ⟨0, "req.valid", .pendingSlot, none⟩,
  ⟨1, "req.consumed", .pendingSlot, none⟩,
  ⟨2, "req.payload.pc", .state, none⟩,
  ⟨3, "req.payload.result", .state, none⟩,
  ⟨4, "req.payload.halt", .state, none⟩,
  ⟨5, "count", .state, none⟩,
  ⟨6, "halted", .state, none⟩,
  ⟨7, "log_pc[0]", .state, none⟩,
  ⟨8, "log_pc[1]", .state, none⟩,
  ⟨9, "log_pc[2]", .state, none⟩,
  ⟨10, "log_pc[3]", .state, none⟩,
  ⟨11, "log_pc[4]", .state, none⟩,
  ⟨12, "log_pc[5]", .state, none⟩,
  ⟨13, "log_pc[6]", .state, none⟩,
  ⟨14, "log_pc[7]", .state, none⟩,
  ⟨15, "log_pc[8]", .state, none⟩,
  ⟨16, "log_pc[9]", .state, none⟩,
  ⟨17, "log_pc[10]", .state, none⟩,
  ⟨18, "log_pc[11]", .state, none⟩,
  ⟨19, "log_pc[12]", .state, none⟩,
  ⟨20, "log_pc[13]", .state, none⟩,
  ⟨21, "log_pc[14]", .state, none⟩,
  ⟨22, "log_pc[15]", .state, none⟩,
  ⟨23, "log_pc[16]", .state, none⟩,
  ⟨24, "log_pc[17]", .state, none⟩,
  ⟨25, "log_pc[18]", .state, none⟩,
  ⟨26, "log_pc[19]", .state, none⟩,
  ⟨27, "log_pc[20]", .state, none⟩,
  ⟨28, "log_pc[21]", .state, none⟩,
  ⟨29, "log_pc[22]", .state, none⟩,
  ⟨30, "log_pc[23]", .state, none⟩,
  ⟨31, "log_pc[24]", .state, none⟩,
  ⟨32, "log_pc[25]", .state, none⟩,
  ⟨33, "log_pc[26]", .state, none⟩,
  ⟨34, "log_pc[27]", .state, none⟩,
  ⟨35, "log_pc[28]", .state, none⟩,
  ⟨36, "log_pc[29]", .state, none⟩,
  ⟨37, "log_pc[30]", .state, none⟩,
  ⟨38, "log_pc[31]", .state, none⟩,
  ⟨39, "log_pc[32]", .state, none⟩,
  ⟨40, "log_pc[33]", .state, none⟩,
  ⟨41, "log_pc[34]", .state, none⟩,
  ⟨42, "log_pc[35]", .state, none⟩,
  ⟨43, "log_pc[36]", .state, none⟩,
  ⟨44, "log_pc[37]", .state, none⟩,
  ⟨45, "log_pc[38]", .state, none⟩,
  ⟨46, "log_pc[39]", .state, none⟩,
  ⟨47, "log_pc[40]", .state, none⟩,
  ⟨48, "log_pc[41]", .state, none⟩,
  ⟨49, "log_pc[42]", .state, none⟩,
  ⟨50, "log_pc[43]", .state, none⟩,
  ⟨51, "log_pc[44]", .state, none⟩,
  ⟨52, "log_pc[45]", .state, none⟩,
  ⟨53, "log_pc[46]", .state, none⟩,
  ⟨54, "log_pc[47]", .state, none⟩,
  ⟨55, "log_pc[48]", .state, none⟩,
  ⟨56, "log_pc[49]", .state, none⟩,
  ⟨57, "log_pc[50]", .state, none⟩,
  ⟨58, "log_pc[51]", .state, none⟩,
  ⟨59, "log_pc[52]", .state, none⟩,
  ⟨60, "log_pc[53]", .state, none⟩,
  ⟨61, "log_pc[54]", .state, none⟩,
  ⟨62, "log_pc[55]", .state, none⟩,
  ⟨63, "log_pc[56]", .state, none⟩,
  ⟨64, "log_pc[57]", .state, none⟩,
  ⟨65, "log_pc[58]", .state, none⟩,
  ⟨66, "log_pc[59]", .state, none⟩,
  ⟨67, "log_pc[60]", .state, none⟩,
  ⟨68, "log_pc[61]", .state, none⟩,
  ⟨69, "log_pc[62]", .state, none⟩,
  ⟨70, "log_pc[63]", .state, none⟩,
  ⟨71, "log_result[0]", .state, none⟩,
  ⟨72, "log_result[1]", .state, none⟩,
  ⟨73, "log_result[2]", .state, none⟩,
  ⟨74, "log_result[3]", .state, none⟩,
  ⟨75, "log_result[4]", .state, none⟩,
  ⟨76, "log_result[5]", .state, none⟩,
  ⟨77, "log_result[6]", .state, none⟩,
  ⟨78, "log_result[7]", .state, none⟩,
  ⟨79, "log_result[8]", .state, none⟩,
  ⟨80, "log_result[9]", .state, none⟩,
  ⟨81, "log_result[10]", .state, none⟩,
  ⟨82, "log_result[11]", .state, none⟩,
  ⟨83, "log_result[12]", .state, none⟩,
  ⟨84, "log_result[13]", .state, none⟩,
  ⟨85, "log_result[14]", .state, none⟩,
  ⟨86, "log_result[15]", .state, none⟩,
  ⟨87, "log_result[16]", .state, none⟩,
  ⟨88, "log_result[17]", .state, none⟩,
  ⟨89, "log_result[18]", .state, none⟩,
  ⟨90, "log_result[19]", .state, none⟩,
  ⟨91, "log_result[20]", .state, none⟩,
  ⟨92, "log_result[21]", .state, none⟩,
  ⟨93, "log_result[22]", .state, none⟩,
  ⟨94, "log_result[23]", .state, none⟩,
  ⟨95, "log_result[24]", .state, none⟩,
  ⟨96, "log_result[25]", .state, none⟩,
  ⟨97, "log_result[26]", .state, none⟩,
  ⟨98, "log_result[27]", .state, none⟩,
  ⟨99, "log_result[28]", .state, none⟩,
  ⟨100, "log_result[29]", .state, none⟩,
  ⟨101, "log_result[30]", .state, none⟩,
  ⟨102, "log_result[31]", .state, none⟩,
  ⟨103, "log_result[32]", .state, none⟩,
  ⟨104, "log_result[33]", .state, none⟩,
  ⟨105, "log_result[34]", .state, none⟩,
  ⟨106, "log_result[35]", .state, none⟩,
  ⟨107, "log_result[36]", .state, none⟩,
  ⟨108, "log_result[37]", .state, none⟩,
  ⟨109, "log_result[38]", .state, none⟩,
  ⟨110, "log_result[39]", .state, none⟩,
  ⟨111, "log_result[40]", .state, none⟩,
  ⟨112, "log_result[41]", .state, none⟩,
  ⟨113, "log_result[42]", .state, none⟩,
  ⟨114, "log_result[43]", .state, none⟩,
  ⟨115, "log_result[44]", .state, none⟩,
  ⟨116, "log_result[45]", .state, none⟩,
  ⟨117, "log_result[46]", .state, none⟩,
  ⟨118, "log_result[47]", .state, none⟩,
  ⟨119, "log_result[48]", .state, none⟩,
  ⟨120, "log_result[49]", .state, none⟩,
  ⟨121, "log_result[50]", .state, none⟩,
  ⟨122, "log_result[51]", .state, none⟩,
  ⟨123, "log_result[52]", .state, none⟩,
  ⟨124, "log_result[53]", .state, none⟩,
  ⟨125, "log_result[54]", .state, none⟩,
  ⟨126, "log_result[55]", .state, none⟩,
  ⟨127, "log_result[56]", .state, none⟩,
  ⟨128, "log_result[57]", .state, none⟩,
  ⟨129, "log_result[58]", .state, none⟩,
  ⟨130, "log_result[59]", .state, none⟩,
  ⟨131, "log_result[60]", .state, none⟩,
  ⟨132, "log_result[61]", .state, none⟩,
  ⟨133, "log_result[62]", .state, none⟩,
  ⟨134, "log_result[63]", .state, none⟩,
]
def RetireSinkCL_actions : List String := ["testbench(RetireSinkCL.recv)", "testbench(RetireSinkCL.retired_count)"]
def RetireSinkCL_edges : List Edge := []
def RetireSinkCL_order : List Nat := [0, 1]
def RetireSinkCL_init : List Nat := [(if false then 1 else 0), (if false then 1 else 0), 0, 0, (if false then 1 else 0), 0, (if false then 1 else 0), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def RetireSinkCL_cse (env : Array Nat) : Array Nat :=
  #[]
private def RetireSinkCL_chunk0 (env cseEnv : Array Nat) : Array Nat :=
  let x140 := (if (env[0]! != 0) then true else (env[1]! != 0))
  let x141 := (env[4]! != 0)
  let x142 := (env[2]! % 4294967296)
  let x143 := (env[3]! % 18446744073709551616)
  let x144 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 0))
  let x145 := (if x144 then x142 else (env[7]! % 4294967296))
  let x146 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 1))
  let x147 := (if x146 then x142 else (env[8]! % 4294967296))
  let x148 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 2))
  let x149 := (if x148 then x142 else (env[9]! % 4294967296))
  let x150 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 3))
  let x151 := (if x150 then x142 else (env[10]! % 4294967296))
  let x152 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 4))
  let x153 := (if x152 then x142 else (env[11]! % 4294967296))
  let x154 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 5))
  let x155 := (if x154 then x142 else (env[12]! % 4294967296))
  let x156 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 6))
  let x157 := (if x156 then x142 else (env[13]! % 4294967296))
  let x158 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 7))
  let x159 := (if x158 then x142 else (env[14]! % 4294967296))
  let x160 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 8))
  let x161 := (if x160 then x142 else (env[15]! % 4294967296))
  let x162 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 9))
  let x163 := (if x162 then x142 else (env[16]! % 4294967296))
  let x164 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 10))
  let x165 := (if x164 then x142 else (env[17]! % 4294967296))
  let x166 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 11))
  let x167 := (if x166 then x142 else (env[18]! % 4294967296))
  let x168 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 12))
  let x169 := (if x168 then x142 else (env[19]! % 4294967296))
  let x170 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 13))
  let x171 := (if x170 then x142 else (env[20]! % 4294967296))
  let x172 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 14))
  let x173 := (if x172 then x142 else (env[21]! % 4294967296))
  let x174 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 15))
  let x175 := (if x174 then x142 else (env[22]! % 4294967296))
  let x176 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 16))
  let x177 := (if x176 then x142 else (env[23]! % 4294967296))
  let x178 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 17))
  let x179 := (if x178 then x142 else (env[24]! % 4294967296))
  let x180 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 18))
  let x181 := (if x180 then x142 else (env[25]! % 4294967296))
  let x182 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 19))
  let x183 := (if x182 then x142 else (env[26]! % 4294967296))
  let x184 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 20))
  let x185 := (if x184 then x142 else (env[27]! % 4294967296))
  let x186 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 21))
  let x187 := (if x186 then x142 else (env[28]! % 4294967296))
  let x188 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 22))
  let x189 := (if x188 then x142 else (env[29]! % 4294967296))
  let x190 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 23))
  let x191 := (if x190 then x142 else (env[30]! % 4294967296))
  let x192 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 24))
  let x193 := (if x192 then x142 else (env[31]! % 4294967296))
  let x194 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 25))
  let x195 := (if x194 then x142 else (env[32]! % 4294967296))
  let x196 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 26))
  let x197 := (if x196 then x142 else (env[33]! % 4294967296))
  let x198 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 27))
  let x199 := (if x198 then x142 else (env[34]! % 4294967296))
  let x200 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 28))
  let x201 := (if x200 then x142 else (env[35]! % 4294967296))
  let x202 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 29))
  let x203 := (if x202 then x142 else (env[36]! % 4294967296))
  env |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x142 |>.push x143 |>.push (if x144 then 1 else 0) |>.push x145 |>.push (if x146 then 1 else 0) |>.push x147 |>.push (if x148 then 1 else 0) |>.push x149 |>.push (if x150 then 1 else 0) |>.push x151 |>.push (if x152 then 1 else 0) |>.push x153 |>.push (if x154 then 1 else 0) |>.push x155 |>.push (if x156 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push x159 |>.push (if x160 then 1 else 0) |>.push x161 |>.push (if x162 then 1 else 0) |>.push x163 |>.push (if x164 then 1 else 0) |>.push x165 |>.push (if x166 then 1 else 0) |>.push x167 |>.push (if x168 then 1 else 0) |>.push x169 |>.push (if x170 then 1 else 0) |>.push x171 |>.push (if x172 then 1 else 0) |>.push x173 |>.push (if x174 then 1 else 0) |>.push x175 |>.push (if x176 then 1 else 0) |>.push x177 |>.push (if x178 then 1 else 0) |>.push x179 |>.push (if x180 then 1 else 0) |>.push x181 |>.push (if x182 then 1 else 0) |>.push x183 |>.push (if x184 then 1 else 0) |>.push x185 |>.push (if x186 then 1 else 0) |>.push x187 |>.push (if x188 then 1 else 0) |>.push x189 |>.push (if x190 then 1 else 0) |>.push x191 |>.push (if x192 then 1 else 0) |>.push x193 |>.push (if x194 then 1 else 0) |>.push x195 |>.push (if x196 then 1 else 0) |>.push x197 |>.push (if x198 then 1 else 0) |>.push x199 |>.push (if x200 then 1 else 0) |>.push x201 |>.push (if x202 then 1 else 0) |>.push x203
private def RetireSinkCL_chunk1 (env cseEnv : Array Nat) : Array Nat :=
  let x204 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 30))
  let x205 := (if x204 then (env[142]! % 4294967296) else (env[37]! % 4294967296))
  let x206 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 31))
  let x207 := (if x206 then (env[142]! % 4294967296) else (env[38]! % 4294967296))
  let x208 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 32))
  let x209 := (if x208 then (env[142]! % 4294967296) else (env[39]! % 4294967296))
  let x210 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 33))
  let x211 := (if x210 then (env[142]! % 4294967296) else (env[40]! % 4294967296))
  let x212 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 34))
  let x213 := (if x212 then (env[142]! % 4294967296) else (env[41]! % 4294967296))
  let x214 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 35))
  let x215 := (if x214 then (env[142]! % 4294967296) else (env[42]! % 4294967296))
  let x216 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 36))
  let x217 := (if x216 then (env[142]! % 4294967296) else (env[43]! % 4294967296))
  let x218 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 37))
  let x219 := (if x218 then (env[142]! % 4294967296) else (env[44]! % 4294967296))
  let x220 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 38))
  let x221 := (if x220 then (env[142]! % 4294967296) else (env[45]! % 4294967296))
  let x222 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 39))
  let x223 := (if x222 then (env[142]! % 4294967296) else (env[46]! % 4294967296))
  let x224 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 40))
  let x225 := (if x224 then (env[142]! % 4294967296) else (env[47]! % 4294967296))
  let x226 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 41))
  let x227 := (if x226 then (env[142]! % 4294967296) else (env[48]! % 4294967296))
  let x228 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 42))
  let x229 := (if x228 then (env[142]! % 4294967296) else (env[49]! % 4294967296))
  let x230 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 43))
  let x231 := (if x230 then (env[142]! % 4294967296) else (env[50]! % 4294967296))
  let x232 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 44))
  let x233 := (if x232 then (env[142]! % 4294967296) else (env[51]! % 4294967296))
  let x234 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 45))
  let x235 := (if x234 then (env[142]! % 4294967296) else (env[52]! % 4294967296))
  let x236 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 46))
  let x237 := (if x236 then (env[142]! % 4294967296) else (env[53]! % 4294967296))
  let x238 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 47))
  let x239 := (if x238 then (env[142]! % 4294967296) else (env[54]! % 4294967296))
  let x240 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 48))
  let x241 := (if x240 then (env[142]! % 4294967296) else (env[55]! % 4294967296))
  let x242 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 49))
  let x243 := (if x242 then (env[142]! % 4294967296) else (env[56]! % 4294967296))
  let x244 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 50))
  let x245 := (if x244 then (env[142]! % 4294967296) else (env[57]! % 4294967296))
  let x246 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 51))
  let x247 := (if x246 then (env[142]! % 4294967296) else (env[58]! % 4294967296))
  let x248 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 52))
  let x249 := (if x248 then (env[142]! % 4294967296) else (env[59]! % 4294967296))
  let x250 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 53))
  let x251 := (if x250 then (env[142]! % 4294967296) else (env[60]! % 4294967296))
  let x252 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 54))
  let x253 := (if x252 then (env[142]! % 4294967296) else (env[61]! % 4294967296))
  let x254 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 55))
  let x255 := (if x254 then (env[142]! % 4294967296) else (env[62]! % 4294967296))
  let x256 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 56))
  let x257 := (if x256 then (env[142]! % 4294967296) else (env[63]! % 4294967296))
  let x258 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 57))
  let x259 := (if x258 then (env[142]! % 4294967296) else (env[64]! % 4294967296))
  let x260 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 58))
  let x261 := (if x260 then (env[142]! % 4294967296) else (env[65]! % 4294967296))
  let x262 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 59))
  let x263 := (if x262 then (env[142]! % 4294967296) else (env[66]! % 4294967296))
  let x264 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 60))
  let x265 := (if x264 then (env[142]! % 4294967296) else (env[67]! % 4294967296))
  let x266 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 61))
  let x267 := (if x266 then (env[142]! % 4294967296) else (env[68]! % 4294967296))
  env |>.push (if x204 then 1 else 0) |>.push x205 |>.push (if x206 then 1 else 0) |>.push x207 |>.push (if x208 then 1 else 0) |>.push x209 |>.push (if x210 then 1 else 0) |>.push x211 |>.push (if x212 then 1 else 0) |>.push x213 |>.push (if x214 then 1 else 0) |>.push x215 |>.push (if x216 then 1 else 0) |>.push x217 |>.push (if x218 then 1 else 0) |>.push x219 |>.push (if x220 then 1 else 0) |>.push x221 |>.push (if x222 then 1 else 0) |>.push x223 |>.push (if x224 then 1 else 0) |>.push x225 |>.push (if x226 then 1 else 0) |>.push x227 |>.push (if x228 then 1 else 0) |>.push x229 |>.push (if x230 then 1 else 0) |>.push x231 |>.push (if x232 then 1 else 0) |>.push x233 |>.push (if x234 then 1 else 0) |>.push x235 |>.push (if x236 then 1 else 0) |>.push x237 |>.push (if x238 then 1 else 0) |>.push x239 |>.push (if x240 then 1 else 0) |>.push x241 |>.push (if x242 then 1 else 0) |>.push x243 |>.push (if x244 then 1 else 0) |>.push x245 |>.push (if x246 then 1 else 0) |>.push x247 |>.push (if x248 then 1 else 0) |>.push x249 |>.push (if x250 then 1 else 0) |>.push x251 |>.push (if x252 then 1 else 0) |>.push x253 |>.push (if x254 then 1 else 0) |>.push x255 |>.push (if x256 then 1 else 0) |>.push x257 |>.push (if x258 then 1 else 0) |>.push x259 |>.push (if x260 then 1 else 0) |>.push x261 |>.push (if x262 then 1 else 0) |>.push x263 |>.push (if x264 then 1 else 0) |>.push x265 |>.push (if x266 then 1 else 0) |>.push x267
private def RetireSinkCL_chunk2 (env cseEnv : Array Nat) : Array Nat :=
  let x268 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 62))
  let x269 := (if x268 then (env[142]! % 4294967296) else (env[69]! % 4294967296))
  let x270 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) == 63))
  let x271 := (if x270 then (env[142]! % 4294967296) else (env[70]! % 4294967296))
  let x272 := (if (env[144]! != 0) then (env[143]! % 18446744073709551616) else (env[71]! % 18446744073709551616))
  let x273 := (if (env[146]! != 0) then (env[143]! % 18446744073709551616) else (env[72]! % 18446744073709551616))
  let x274 := (if (env[148]! != 0) then (env[143]! % 18446744073709551616) else (env[73]! % 18446744073709551616))
  let x275 := (if (env[150]! != 0) then (env[143]! % 18446744073709551616) else (env[74]! % 18446744073709551616))
  let x276 := (if (env[152]! != 0) then (env[143]! % 18446744073709551616) else (env[75]! % 18446744073709551616))
  let x277 := (if (env[154]! != 0) then (env[143]! % 18446744073709551616) else (env[76]! % 18446744073709551616))
  let x278 := (if (env[156]! != 0) then (env[143]! % 18446744073709551616) else (env[77]! % 18446744073709551616))
  let x279 := (if (env[158]! != 0) then (env[143]! % 18446744073709551616) else (env[78]! % 18446744073709551616))
  let x280 := (if (env[160]! != 0) then (env[143]! % 18446744073709551616) else (env[79]! % 18446744073709551616))
  let x281 := (if (env[162]! != 0) then (env[143]! % 18446744073709551616) else (env[80]! % 18446744073709551616))
  let x282 := (if (env[164]! != 0) then (env[143]! % 18446744073709551616) else (env[81]! % 18446744073709551616))
  let x283 := (if (env[166]! != 0) then (env[143]! % 18446744073709551616) else (env[82]! % 18446744073709551616))
  let x284 := (if (env[168]! != 0) then (env[143]! % 18446744073709551616) else (env[83]! % 18446744073709551616))
  let x285 := (if (env[170]! != 0) then (env[143]! % 18446744073709551616) else (env[84]! % 18446744073709551616))
  let x286 := (if (env[172]! != 0) then (env[143]! % 18446744073709551616) else (env[85]! % 18446744073709551616))
  let x287 := (if (env[174]! != 0) then (env[143]! % 18446744073709551616) else (env[86]! % 18446744073709551616))
  let x288 := (if (env[176]! != 0) then (env[143]! % 18446744073709551616) else (env[87]! % 18446744073709551616))
  let x289 := (if (env[178]! != 0) then (env[143]! % 18446744073709551616) else (env[88]! % 18446744073709551616))
  let x290 := (if (env[180]! != 0) then (env[143]! % 18446744073709551616) else (env[89]! % 18446744073709551616))
  let x291 := (if (env[182]! != 0) then (env[143]! % 18446744073709551616) else (env[90]! % 18446744073709551616))
  let x292 := (if (env[184]! != 0) then (env[143]! % 18446744073709551616) else (env[91]! % 18446744073709551616))
  let x293 := (if (env[186]! != 0) then (env[143]! % 18446744073709551616) else (env[92]! % 18446744073709551616))
  let x294 := (if (env[188]! != 0) then (env[143]! % 18446744073709551616) else (env[93]! % 18446744073709551616))
  let x295 := (if (env[190]! != 0) then (env[143]! % 18446744073709551616) else (env[94]! % 18446744073709551616))
  let x296 := (if (env[192]! != 0) then (env[143]! % 18446744073709551616) else (env[95]! % 18446744073709551616))
  let x297 := (if (env[194]! != 0) then (env[143]! % 18446744073709551616) else (env[96]! % 18446744073709551616))
  let x298 := (if (env[196]! != 0) then (env[143]! % 18446744073709551616) else (env[97]! % 18446744073709551616))
  let x299 := (if (env[198]! != 0) then (env[143]! % 18446744073709551616) else (env[98]! % 18446744073709551616))
  let x300 := (if (env[200]! != 0) then (env[143]! % 18446744073709551616) else (env[99]! % 18446744073709551616))
  let x301 := (if (env[202]! != 0) then (env[143]! % 18446744073709551616) else (env[100]! % 18446744073709551616))
  let x302 := (if (env[204]! != 0) then (env[143]! % 18446744073709551616) else (env[101]! % 18446744073709551616))
  let x303 := (if (env[206]! != 0) then (env[143]! % 18446744073709551616) else (env[102]! % 18446744073709551616))
  let x304 := (if (env[208]! != 0) then (env[143]! % 18446744073709551616) else (env[103]! % 18446744073709551616))
  let x305 := (if (env[210]! != 0) then (env[143]! % 18446744073709551616) else (env[104]! % 18446744073709551616))
  let x306 := (if (env[212]! != 0) then (env[143]! % 18446744073709551616) else (env[105]! % 18446744073709551616))
  let x307 := (if (env[214]! != 0) then (env[143]! % 18446744073709551616) else (env[106]! % 18446744073709551616))
  let x308 := (if (env[216]! != 0) then (env[143]! % 18446744073709551616) else (env[107]! % 18446744073709551616))
  let x309 := (if (env[218]! != 0) then (env[143]! % 18446744073709551616) else (env[108]! % 18446744073709551616))
  let x310 := (if (env[220]! != 0) then (env[143]! % 18446744073709551616) else (env[109]! % 18446744073709551616))
  let x311 := (if (env[222]! != 0) then (env[143]! % 18446744073709551616) else (env[110]! % 18446744073709551616))
  let x312 := (if (env[224]! != 0) then (env[143]! % 18446744073709551616) else (env[111]! % 18446744073709551616))
  let x313 := (if (env[226]! != 0) then (env[143]! % 18446744073709551616) else (env[112]! % 18446744073709551616))
  let x314 := (if (env[228]! != 0) then (env[143]! % 18446744073709551616) else (env[113]! % 18446744073709551616))
  let x315 := (if (env[230]! != 0) then (env[143]! % 18446744073709551616) else (env[114]! % 18446744073709551616))
  let x316 := (if (env[232]! != 0) then (env[143]! % 18446744073709551616) else (env[115]! % 18446744073709551616))
  let x317 := (if (env[234]! != 0) then (env[143]! % 18446744073709551616) else (env[116]! % 18446744073709551616))
  let x318 := (if (env[236]! != 0) then (env[143]! % 18446744073709551616) else (env[117]! % 18446744073709551616))
  let x319 := (if (env[238]! != 0) then (env[143]! % 18446744073709551616) else (env[118]! % 18446744073709551616))
  let x320 := (if (env[240]! != 0) then (env[143]! % 18446744073709551616) else (env[119]! % 18446744073709551616))
  let x321 := (if (env[242]! != 0) then (env[143]! % 18446744073709551616) else (env[120]! % 18446744073709551616))
  let x322 := (if (env[244]! != 0) then (env[143]! % 18446744073709551616) else (env[121]! % 18446744073709551616))
  let x323 := (if (env[246]! != 0) then (env[143]! % 18446744073709551616) else (env[122]! % 18446744073709551616))
  let x324 := (if (env[248]! != 0) then (env[143]! % 18446744073709551616) else (env[123]! % 18446744073709551616))
  let x325 := (if (env[250]! != 0) then (env[143]! % 18446744073709551616) else (env[124]! % 18446744073709551616))
  let x326 := (if (env[252]! != 0) then (env[143]! % 18446744073709551616) else (env[125]! % 18446744073709551616))
  let x327 := (if (env[254]! != 0) then (env[143]! % 18446744073709551616) else (env[126]! % 18446744073709551616))
  let x328 := (if (env[256]! != 0) then (env[143]! % 18446744073709551616) else (env[127]! % 18446744073709551616))
  let x329 := (if (env[258]! != 0) then (env[143]! % 18446744073709551616) else (env[128]! % 18446744073709551616))
  let x330 := (if (env[260]! != 0) then (env[143]! % 18446744073709551616) else (env[129]! % 18446744073709551616))
  let x331 := (if (env[262]! != 0) then (env[143]! % 18446744073709551616) else (env[130]! % 18446744073709551616))
  env |>.push (if x268 then 1 else 0) |>.push x269 |>.push (if x270 then 1 else 0) |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push x282 |>.push x283 |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x289 |>.push x290 |>.push x291 |>.push x292 |>.push x293 |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x303 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push x308 |>.push x309 |>.push x310 |>.push x311 |>.push x312 |>.push x313 |>.push x314 |>.push x315 |>.push x316 |>.push x317 |>.push x318 |>.push x319 |>.push x320 |>.push x321 |>.push x322 |>.push x323 |>.push x324 |>.push x325 |>.push x326 |>.push x327 |>.push x328 |>.push x329 |>.push x330 |>.push x331
private def RetireSinkCL_chunk3 (env cseEnv : Array Nat) : Array Nat :=
  let x332 := (if (env[264]! != 0) then (env[143]! % 18446744073709551616) else (env[131]! % 18446744073709551616))
  let x333 := (if (env[266]! != 0) then (env[143]! % 18446744073709551616) else (env[132]! % 18446744073709551616))
  let x334 := (if (env[268]! != 0) then (env[143]! % 18446744073709551616) else (env[133]! % 18446744073709551616))
  let x335 := (if (env[270]! != 0) then (env[143]! % 18446744073709551616) else (env[134]! % 18446744073709551616))
  let x336 := (if (env[0]! != 0) then (((env[5]! % 18446744073709551616) + 1) % 18446744073709551616) else (env[5]! % 18446744073709551616))
  let x337 := (if ((env[0]! != 0) && (env[141]! != 0)) then true else (env[6]! != 0))
  let x338 := (if (env[140]! != 0) then false else (env[0]! != 0))
  let x339 := (if (env[140]! != 0) then false else (env[140]! != 0))
  let x340 := (env[138]! != 0)
  let x341 := (env[136]! % 4294967296)
  let x342 := (env[137]! % 18446744073709551616)
  let x343 := (if (env[135]! != 0) then true else x338)
  let x344 := (if (env[135]! != 0) then false else x339)
  let x345 := (if (env[135]! != 0) then x340 else (env[4]! != 0))
  let x346 := (if (env[135]! != 0) then x341 else (env[2]! % 4294967296))
  let x347 := (if (env[135]! != 0) then x342 else (env[3]! % 18446744073709551616))
  env |>.push x332 |>.push x333 |>.push x334 |>.push x335 |>.push x336 |>.push (if x337 then 1 else 0) |>.push (if x338 then 1 else 0) |>.push (if x339 then 1 else 0) |>.push (if x340 then 1 else 0) |>.push x341 |>.push x342 |>.push (if x343 then 1 else 0) |>.push (if x344 then 1 else 0) |>.push (if x345 then 1 else 0) |>.push x346 |>.push x347
def RetireSinkCL_step (state inputs : List Nat) :
    List Nat × List Nat × List Nat × Bool :=
  let env := (state ++ inputs).toArray
  let cseEnv := RetireSinkCL_cse env
  let env := RetireSinkCL_chunk0 env cseEnv
  let env := RetireSinkCL_chunk1 env cseEnv
  let env := RetireSinkCL_chunk2 env cseEnv
  let env := RetireSinkCL_chunk3 env cseEnv
  let cse0 := ((env[0]! != 0) && ((env[5]! % 18446744073709551616) >= 64))
  ([(if (env[343]! != 0) then 1 else 0), (if (env[344]! != 0) then 1 else 0), (env[346]! % 4294967296), (env[347]! % 18446744073709551616), (if (env[345]! != 0) then 1 else 0), (env[336]! % 18446744073709551616), (if (env[337]! != 0) then 1 else 0), (env[145]! % 4294967296), (env[147]! % 4294967296), (env[149]! % 4294967296), (env[151]! % 4294967296), (env[153]! % 4294967296), (env[155]! % 4294967296), (env[157]! % 4294967296), (env[159]! % 4294967296), (env[161]! % 4294967296), (env[163]! % 4294967296), (env[165]! % 4294967296), (env[167]! % 4294967296), (env[169]! % 4294967296), (env[171]! % 4294967296), (env[173]! % 4294967296), (env[175]! % 4294967296), (env[177]! % 4294967296), (env[179]! % 4294967296), (env[181]! % 4294967296), (env[183]! % 4294967296), (env[185]! % 4294967296), (env[187]! % 4294967296), (env[189]! % 4294967296), (env[191]! % 4294967296), (env[193]! % 4294967296), (env[195]! % 4294967296), (env[197]! % 4294967296), (env[199]! % 4294967296), (env[201]! % 4294967296), (env[203]! % 4294967296), (env[205]! % 4294967296), (env[207]! % 4294967296), (env[209]! % 4294967296), (env[211]! % 4294967296), (env[213]! % 4294967296), (env[215]! % 4294967296), (env[217]! % 4294967296), (env[219]! % 4294967296), (env[221]! % 4294967296), (env[223]! % 4294967296), (env[225]! % 4294967296), (env[227]! % 4294967296), (env[229]! % 4294967296), (env[231]! % 4294967296), (env[233]! % 4294967296), (env[235]! % 4294967296), (env[237]! % 4294967296), (env[239]! % 4294967296), (env[241]! % 4294967296), (env[243]! % 4294967296), (env[245]! % 4294967296), (env[247]! % 4294967296), (env[249]! % 4294967296), (env[251]! % 4294967296), (env[253]! % 4294967296), (env[255]! % 4294967296), (env[257]! % 4294967296), (env[259]! % 4294967296), (env[261]! % 4294967296), (env[263]! % 4294967296), (env[265]! % 4294967296), (env[267]! % 4294967296), (env[269]! % 4294967296), (env[271]! % 4294967296), (env[272]! % 18446744073709551616), (env[273]! % 18446744073709551616), (env[274]! % 18446744073709551616), (env[275]! % 18446744073709551616), (env[276]! % 18446744073709551616), (env[277]! % 18446744073709551616), (env[278]! % 18446744073709551616), (env[279]! % 18446744073709551616), (env[280]! % 18446744073709551616), (env[281]! % 18446744073709551616), (env[282]! % 18446744073709551616), (env[283]! % 18446744073709551616), (env[284]! % 18446744073709551616), (env[285]! % 18446744073709551616), (env[286]! % 18446744073709551616), (env[287]! % 18446744073709551616), (env[288]! % 18446744073709551616), (env[289]! % 18446744073709551616), (env[290]! % 18446744073709551616), (env[291]! % 18446744073709551616), (env[292]! % 18446744073709551616), (env[293]! % 18446744073709551616), (env[294]! % 18446744073709551616), (env[295]! % 18446744073709551616), (env[296]! % 18446744073709551616), (env[297]! % 18446744073709551616), (env[298]! % 18446744073709551616), (env[299]! % 18446744073709551616), (env[300]! % 18446744073709551616), (env[301]! % 18446744073709551616), (env[302]! % 18446744073709551616), (env[303]! % 18446744073709551616), (env[304]! % 18446744073709551616), (env[305]! % 18446744073709551616), (env[306]! % 18446744073709551616), (env[307]! % 18446744073709551616), (env[308]! % 18446744073709551616), (env[309]! % 18446744073709551616), (env[310]! % 18446744073709551616), (env[311]! % 18446744073709551616), (env[312]! % 18446744073709551616), (env[313]! % 18446744073709551616), (env[314]! % 18446744073709551616), (env[315]! % 18446744073709551616), (env[316]! % 18446744073709551616), (env[317]! % 18446744073709551616), (env[318]! % 18446744073709551616), (env[319]! % 18446744073709551616), (env[320]! % 18446744073709551616), (env[321]! % 18446744073709551616), (env[322]! % 18446744073709551616), (env[323]! % 18446744073709551616), (env[324]! % 18446744073709551616), (env[325]! % 18446744073709551616), (env[326]! % 18446744073709551616), (env[327]! % 18446744073709551616), (env[328]! % 18446744073709551616), (env[329]! % 18446744073709551616), (env[330]! % 18446744073709551616), (env[331]! % 18446744073709551616), (env[332]! % 18446744073709551616), (env[333]! % 18446744073709551616), (env[334]! % 18446744073709551616), (env[335]! % 18446744073709551616)], [(if (env[139]! != 0) then (env[336]! % 18446744073709551616) else 0)], [(if (cse0 || cse0) then 1 else 0), (if ((env[0]! != 0) && ((((env[5]! % 18446744073709551616) + 1) % 18446744073709551616) < (env[5]! % 18446744073709551616))) then 1 else 0), (if (((env[0]! != 0) && ((!(env[0]! != 0)) || (env[1]! != 0))) || ((env[135]! != 0) && (env[338]! != 0) && (!(env[339]! != 0)))) then 1 else 0)], (((!(env[135]! != 0)) || (((env[336]! % 18446744073709551616) < 64) && ((!(env[338]! != 0)) || (env[339]! != 0))))))
private def RetireSinkCL_commitBody_chunk0 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x140 := (if (reads[0]! != 0) then true else (reads[1]! != 0))
  let x141 := (reads[4]! != 0)
  let x142 := (reads[2]! % 4294967296)
  let x143 := (reads[3]! % 18446744073709551616)
  let x144 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 0))
  let x145 := (if x144 then x142 else (reads[7]! % 4294967296))
  let x146 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 1))
  let x147 := (if x146 then x142 else (reads[8]! % 4294967296))
  let x148 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 2))
  let x149 := (if x148 then x142 else (reads[9]! % 4294967296))
  let x150 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 3))
  let x151 := (if x150 then x142 else (reads[10]! % 4294967296))
  let x152 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 4))
  let x153 := (if x152 then x142 else (reads[11]! % 4294967296))
  let x154 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 5))
  let x155 := (if x154 then x142 else (reads[12]! % 4294967296))
  let x156 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 6))
  let x157 := (if x156 then x142 else (reads[13]! % 4294967296))
  let x158 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 7))
  let x159 := (if x158 then x142 else (reads[14]! % 4294967296))
  let x160 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 8))
  let x161 := (if x160 then x142 else (reads[15]! % 4294967296))
  let x162 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 9))
  let x163 := (if x162 then x142 else (reads[16]! % 4294967296))
  let x164 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 10))
  let x165 := (if x164 then x142 else (reads[17]! % 4294967296))
  let x166 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 11))
  let x167 := (if x166 then x142 else (reads[18]! % 4294967296))
  let x168 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 12))
  let x169 := (if x168 then x142 else (reads[19]! % 4294967296))
  let x170 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 13))
  let x171 := (if x170 then x142 else (reads[20]! % 4294967296))
  let x172 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 14))
  let x173 := (if x172 then x142 else (reads[21]! % 4294967296))
  let x174 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 15))
  let x175 := (if x174 then x142 else (reads[22]! % 4294967296))
  let x176 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 16))
  let x177 := (if x176 then x142 else (reads[23]! % 4294967296))
  let x178 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 17))
  let x179 := (if x178 then x142 else (reads[24]! % 4294967296))
  let x180 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 18))
  let x181 := (if x180 then x142 else (reads[25]! % 4294967296))
  let x182 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 19))
  let x183 := (if x182 then x142 else (reads[26]! % 4294967296))
  let x184 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 20))
  let x185 := (if x184 then x142 else (reads[27]! % 4294967296))
  let x186 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 21))
  let x187 := (if x186 then x142 else (reads[28]! % 4294967296))
  env |>.push (if x140 then 1 else 0) |>.push (if x141 then 1 else 0) |>.push x142 |>.push x143 |>.push (if x144 then 1 else 0) |>.push x145 |>.push (if x146 then 1 else 0) |>.push x147 |>.push (if x148 then 1 else 0) |>.push x149 |>.push (if x150 then 1 else 0) |>.push x151 |>.push (if x152 then 1 else 0) |>.push x153 |>.push (if x154 then 1 else 0) |>.push x155 |>.push (if x156 then 1 else 0) |>.push x157 |>.push (if x158 then 1 else 0) |>.push x159 |>.push (if x160 then 1 else 0) |>.push x161 |>.push (if x162 then 1 else 0) |>.push x163 |>.push (if x164 then 1 else 0) |>.push x165 |>.push (if x166 then 1 else 0) |>.push x167 |>.push (if x168 then 1 else 0) |>.push x169 |>.push (if x170 then 1 else 0) |>.push x171 |>.push (if x172 then 1 else 0) |>.push x173 |>.push (if x174 then 1 else 0) |>.push x175 |>.push (if x176 then 1 else 0) |>.push x177 |>.push (if x178 then 1 else 0) |>.push x179 |>.push (if x180 then 1 else 0) |>.push x181 |>.push (if x182 then 1 else 0) |>.push x183 |>.push (if x184 then 1 else 0) |>.push x185 |>.push (if x186 then 1 else 0) |>.push x187
private def RetireSinkCL_commitBody_chunk1 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x188 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 22))
  let x189 := (if x188 then (env[2]! % 4294967296) else (reads[29]! % 4294967296))
  let x190 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 23))
  let x191 := (if x190 then (env[2]! % 4294967296) else (reads[30]! % 4294967296))
  let x192 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 24))
  let x193 := (if x192 then (env[2]! % 4294967296) else (reads[31]! % 4294967296))
  let x194 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 25))
  let x195 := (if x194 then (env[2]! % 4294967296) else (reads[32]! % 4294967296))
  let x196 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 26))
  let x197 := (if x196 then (env[2]! % 4294967296) else (reads[33]! % 4294967296))
  let x198 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 27))
  let x199 := (if x198 then (env[2]! % 4294967296) else (reads[34]! % 4294967296))
  let x200 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 28))
  let x201 := (if x200 then (env[2]! % 4294967296) else (reads[35]! % 4294967296))
  let x202 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 29))
  let x203 := (if x202 then (env[2]! % 4294967296) else (reads[36]! % 4294967296))
  let x204 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 30))
  let x205 := (if x204 then (env[2]! % 4294967296) else (reads[37]! % 4294967296))
  let x206 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 31))
  let x207 := (if x206 then (env[2]! % 4294967296) else (reads[38]! % 4294967296))
  let x208 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 32))
  let x209 := (if x208 then (env[2]! % 4294967296) else (reads[39]! % 4294967296))
  let x210 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 33))
  let x211 := (if x210 then (env[2]! % 4294967296) else (reads[40]! % 4294967296))
  let x212 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 34))
  let x213 := (if x212 then (env[2]! % 4294967296) else (reads[41]! % 4294967296))
  let x214 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 35))
  let x215 := (if x214 then (env[2]! % 4294967296) else (reads[42]! % 4294967296))
  let x216 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 36))
  let x217 := (if x216 then (env[2]! % 4294967296) else (reads[43]! % 4294967296))
  let x218 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 37))
  let x219 := (if x218 then (env[2]! % 4294967296) else (reads[44]! % 4294967296))
  let x220 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 38))
  let x221 := (if x220 then (env[2]! % 4294967296) else (reads[45]! % 4294967296))
  let x222 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 39))
  let x223 := (if x222 then (env[2]! % 4294967296) else (reads[46]! % 4294967296))
  let x224 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 40))
  let x225 := (if x224 then (env[2]! % 4294967296) else (reads[47]! % 4294967296))
  let x226 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 41))
  let x227 := (if x226 then (env[2]! % 4294967296) else (reads[48]! % 4294967296))
  let x228 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 42))
  let x229 := (if x228 then (env[2]! % 4294967296) else (reads[49]! % 4294967296))
  let x230 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 43))
  let x231 := (if x230 then (env[2]! % 4294967296) else (reads[50]! % 4294967296))
  let x232 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 44))
  let x233 := (if x232 then (env[2]! % 4294967296) else (reads[51]! % 4294967296))
  let x234 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 45))
  let x235 := (if x234 then (env[2]! % 4294967296) else (reads[52]! % 4294967296))
  env |>.push (if x188 then 1 else 0) |>.push x189 |>.push (if x190 then 1 else 0) |>.push x191 |>.push (if x192 then 1 else 0) |>.push x193 |>.push (if x194 then 1 else 0) |>.push x195 |>.push (if x196 then 1 else 0) |>.push x197 |>.push (if x198 then 1 else 0) |>.push x199 |>.push (if x200 then 1 else 0) |>.push x201 |>.push (if x202 then 1 else 0) |>.push x203 |>.push (if x204 then 1 else 0) |>.push x205 |>.push (if x206 then 1 else 0) |>.push x207 |>.push (if x208 then 1 else 0) |>.push x209 |>.push (if x210 then 1 else 0) |>.push x211 |>.push (if x212 then 1 else 0) |>.push x213 |>.push (if x214 then 1 else 0) |>.push x215 |>.push (if x216 then 1 else 0) |>.push x217 |>.push (if x218 then 1 else 0) |>.push x219 |>.push (if x220 then 1 else 0) |>.push x221 |>.push (if x222 then 1 else 0) |>.push x223 |>.push (if x224 then 1 else 0) |>.push x225 |>.push (if x226 then 1 else 0) |>.push x227 |>.push (if x228 then 1 else 0) |>.push x229 |>.push (if x230 then 1 else 0) |>.push x231 |>.push (if x232 then 1 else 0) |>.push x233 |>.push (if x234 then 1 else 0) |>.push x235
private def RetireSinkCL_commitBody_chunk2 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x236 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 46))
  let x237 := (if x236 then (env[2]! % 4294967296) else (reads[53]! % 4294967296))
  let x238 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 47))
  let x239 := (if x238 then (env[2]! % 4294967296) else (reads[54]! % 4294967296))
  let x240 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 48))
  let x241 := (if x240 then (env[2]! % 4294967296) else (reads[55]! % 4294967296))
  let x242 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 49))
  let x243 := (if x242 then (env[2]! % 4294967296) else (reads[56]! % 4294967296))
  let x244 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 50))
  let x245 := (if x244 then (env[2]! % 4294967296) else (reads[57]! % 4294967296))
  let x246 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 51))
  let x247 := (if x246 then (env[2]! % 4294967296) else (reads[58]! % 4294967296))
  let x248 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 52))
  let x249 := (if x248 then (env[2]! % 4294967296) else (reads[59]! % 4294967296))
  let x250 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 53))
  let x251 := (if x250 then (env[2]! % 4294967296) else (reads[60]! % 4294967296))
  let x252 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 54))
  let x253 := (if x252 then (env[2]! % 4294967296) else (reads[61]! % 4294967296))
  let x254 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 55))
  let x255 := (if x254 then (env[2]! % 4294967296) else (reads[62]! % 4294967296))
  let x256 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 56))
  let x257 := (if x256 then (env[2]! % 4294967296) else (reads[63]! % 4294967296))
  let x258 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 57))
  let x259 := (if x258 then (env[2]! % 4294967296) else (reads[64]! % 4294967296))
  let x260 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 58))
  let x261 := (if x260 then (env[2]! % 4294967296) else (reads[65]! % 4294967296))
  let x262 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 59))
  let x263 := (if x262 then (env[2]! % 4294967296) else (reads[66]! % 4294967296))
  let x264 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 60))
  let x265 := (if x264 then (env[2]! % 4294967296) else (reads[67]! % 4294967296))
  let x266 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 61))
  let x267 := (if x266 then (env[2]! % 4294967296) else (reads[68]! % 4294967296))
  let x268 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 62))
  let x269 := (if x268 then (env[2]! % 4294967296) else (reads[69]! % 4294967296))
  let x270 := ((reads[0]! != 0) && ((reads[5]! % 18446744073709551616) == 63))
  let x271 := (if x270 then (env[2]! % 4294967296) else (reads[70]! % 4294967296))
  let x272 := (if (env[4]! != 0) then (env[3]! % 18446744073709551616) else (reads[71]! % 18446744073709551616))
  let x273 := (if (env[6]! != 0) then (env[3]! % 18446744073709551616) else (reads[72]! % 18446744073709551616))
  let x274 := (if (env[8]! != 0) then (env[3]! % 18446744073709551616) else (reads[73]! % 18446744073709551616))
  let x275 := (if (env[10]! != 0) then (env[3]! % 18446744073709551616) else (reads[74]! % 18446744073709551616))
  let x276 := (if (env[12]! != 0) then (env[3]! % 18446744073709551616) else (reads[75]! % 18446744073709551616))
  let x277 := (if (env[14]! != 0) then (env[3]! % 18446744073709551616) else (reads[76]! % 18446744073709551616))
  let x278 := (if (env[16]! != 0) then (env[3]! % 18446744073709551616) else (reads[77]! % 18446744073709551616))
  let x279 := (if (env[18]! != 0) then (env[3]! % 18446744073709551616) else (reads[78]! % 18446744073709551616))
  let x280 := (if (env[20]! != 0) then (env[3]! % 18446744073709551616) else (reads[79]! % 18446744073709551616))
  let x281 := (if (env[22]! != 0) then (env[3]! % 18446744073709551616) else (reads[80]! % 18446744073709551616))
  let x282 := (if (env[24]! != 0) then (env[3]! % 18446744073709551616) else (reads[81]! % 18446744073709551616))
  let x283 := (if (env[26]! != 0) then (env[3]! % 18446744073709551616) else (reads[82]! % 18446744073709551616))
  env |>.push (if x236 then 1 else 0) |>.push x237 |>.push (if x238 then 1 else 0) |>.push x239 |>.push (if x240 then 1 else 0) |>.push x241 |>.push (if x242 then 1 else 0) |>.push x243 |>.push (if x244 then 1 else 0) |>.push x245 |>.push (if x246 then 1 else 0) |>.push x247 |>.push (if x248 then 1 else 0) |>.push x249 |>.push (if x250 then 1 else 0) |>.push x251 |>.push (if x252 then 1 else 0) |>.push x253 |>.push (if x254 then 1 else 0) |>.push x255 |>.push (if x256 then 1 else 0) |>.push x257 |>.push (if x258 then 1 else 0) |>.push x259 |>.push (if x260 then 1 else 0) |>.push x261 |>.push (if x262 then 1 else 0) |>.push x263 |>.push (if x264 then 1 else 0) |>.push x265 |>.push (if x266 then 1 else 0) |>.push x267 |>.push (if x268 then 1 else 0) |>.push x269 |>.push (if x270 then 1 else 0) |>.push x271 |>.push x272 |>.push x273 |>.push x274 |>.push x275 |>.push x276 |>.push x277 |>.push x278 |>.push x279 |>.push x280 |>.push x281 |>.push x282 |>.push x283
private def RetireSinkCL_commitBody_chunk3 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x284 := (if (env[28]! != 0) then (env[3]! % 18446744073709551616) else (reads[83]! % 18446744073709551616))
  let x285 := (if (env[30]! != 0) then (env[3]! % 18446744073709551616) else (reads[84]! % 18446744073709551616))
  let x286 := (if (env[32]! != 0) then (env[3]! % 18446744073709551616) else (reads[85]! % 18446744073709551616))
  let x287 := (if (env[34]! != 0) then (env[3]! % 18446744073709551616) else (reads[86]! % 18446744073709551616))
  let x288 := (if (env[36]! != 0) then (env[3]! % 18446744073709551616) else (reads[87]! % 18446744073709551616))
  let x289 := (if (env[38]! != 0) then (env[3]! % 18446744073709551616) else (reads[88]! % 18446744073709551616))
  let x290 := (if (env[40]! != 0) then (env[3]! % 18446744073709551616) else (reads[89]! % 18446744073709551616))
  let x291 := (if (env[42]! != 0) then (env[3]! % 18446744073709551616) else (reads[90]! % 18446744073709551616))
  let x292 := (if (env[44]! != 0) then (env[3]! % 18446744073709551616) else (reads[91]! % 18446744073709551616))
  let x293 := (if (env[46]! != 0) then (env[3]! % 18446744073709551616) else (reads[92]! % 18446744073709551616))
  let x294 := (if (env[48]! != 0) then (env[3]! % 18446744073709551616) else (reads[93]! % 18446744073709551616))
  let x295 := (if (env[50]! != 0) then (env[3]! % 18446744073709551616) else (reads[94]! % 18446744073709551616))
  let x296 := (if (env[52]! != 0) then (env[3]! % 18446744073709551616) else (reads[95]! % 18446744073709551616))
  let x297 := (if (env[54]! != 0) then (env[3]! % 18446744073709551616) else (reads[96]! % 18446744073709551616))
  let x298 := (if (env[56]! != 0) then (env[3]! % 18446744073709551616) else (reads[97]! % 18446744073709551616))
  let x299 := (if (env[58]! != 0) then (env[3]! % 18446744073709551616) else (reads[98]! % 18446744073709551616))
  let x300 := (if (env[60]! != 0) then (env[3]! % 18446744073709551616) else (reads[99]! % 18446744073709551616))
  let x301 := (if (env[62]! != 0) then (env[3]! % 18446744073709551616) else (reads[100]! % 18446744073709551616))
  let x302 := (if (env[64]! != 0) then (env[3]! % 18446744073709551616) else (reads[101]! % 18446744073709551616))
  let x303 := (if (env[66]! != 0) then (env[3]! % 18446744073709551616) else (reads[102]! % 18446744073709551616))
  let x304 := (if (env[68]! != 0) then (env[3]! % 18446744073709551616) else (reads[103]! % 18446744073709551616))
  let x305 := (if (env[70]! != 0) then (env[3]! % 18446744073709551616) else (reads[104]! % 18446744073709551616))
  let x306 := (if (env[72]! != 0) then (env[3]! % 18446744073709551616) else (reads[105]! % 18446744073709551616))
  let x307 := (if (env[74]! != 0) then (env[3]! % 18446744073709551616) else (reads[106]! % 18446744073709551616))
  let x308 := (if (env[76]! != 0) then (env[3]! % 18446744073709551616) else (reads[107]! % 18446744073709551616))
  let x309 := (if (env[78]! != 0) then (env[3]! % 18446744073709551616) else (reads[108]! % 18446744073709551616))
  let x310 := (if (env[80]! != 0) then (env[3]! % 18446744073709551616) else (reads[109]! % 18446744073709551616))
  let x311 := (if (env[82]! != 0) then (env[3]! % 18446744073709551616) else (reads[110]! % 18446744073709551616))
  let x312 := (if (env[84]! != 0) then (env[3]! % 18446744073709551616) else (reads[111]! % 18446744073709551616))
  let x313 := (if (env[86]! != 0) then (env[3]! % 18446744073709551616) else (reads[112]! % 18446744073709551616))
  let x314 := (if (env[88]! != 0) then (env[3]! % 18446744073709551616) else (reads[113]! % 18446744073709551616))
  let x315 := (if (env[90]! != 0) then (env[3]! % 18446744073709551616) else (reads[114]! % 18446744073709551616))
  let x316 := (if (env[92]! != 0) then (env[3]! % 18446744073709551616) else (reads[115]! % 18446744073709551616))
  let x317 := (if (env[94]! != 0) then (env[3]! % 18446744073709551616) else (reads[116]! % 18446744073709551616))
  let x318 := (if (env[96]! != 0) then (env[3]! % 18446744073709551616) else (reads[117]! % 18446744073709551616))
  let x319 := (if (env[98]! != 0) then (env[3]! % 18446744073709551616) else (reads[118]! % 18446744073709551616))
  let x320 := (if (env[100]! != 0) then (env[3]! % 18446744073709551616) else (reads[119]! % 18446744073709551616))
  let x321 := (if (env[102]! != 0) then (env[3]! % 18446744073709551616) else (reads[120]! % 18446744073709551616))
  let x322 := (if (env[104]! != 0) then (env[3]! % 18446744073709551616) else (reads[121]! % 18446744073709551616))
  let x323 := (if (env[106]! != 0) then (env[3]! % 18446744073709551616) else (reads[122]! % 18446744073709551616))
  let x324 := (if (env[108]! != 0) then (env[3]! % 18446744073709551616) else (reads[123]! % 18446744073709551616))
  let x325 := (if (env[110]! != 0) then (env[3]! % 18446744073709551616) else (reads[124]! % 18446744073709551616))
  let x326 := (if (env[112]! != 0) then (env[3]! % 18446744073709551616) else (reads[125]! % 18446744073709551616))
  let x327 := (if (env[114]! != 0) then (env[3]! % 18446744073709551616) else (reads[126]! % 18446744073709551616))
  let x328 := (if (env[116]! != 0) then (env[3]! % 18446744073709551616) else (reads[127]! % 18446744073709551616))
  let x329 := (if (env[118]! != 0) then (env[3]! % 18446744073709551616) else (reads[128]! % 18446744073709551616))
  let x330 := (if (env[120]! != 0) then (env[3]! % 18446744073709551616) else (reads[129]! % 18446744073709551616))
  let x331 := (if (env[122]! != 0) then (env[3]! % 18446744073709551616) else (reads[130]! % 18446744073709551616))
  env |>.push x284 |>.push x285 |>.push x286 |>.push x287 |>.push x288 |>.push x289 |>.push x290 |>.push x291 |>.push x292 |>.push x293 |>.push x294 |>.push x295 |>.push x296 |>.push x297 |>.push x298 |>.push x299 |>.push x300 |>.push x301 |>.push x302 |>.push x303 |>.push x304 |>.push x305 |>.push x306 |>.push x307 |>.push x308 |>.push x309 |>.push x310 |>.push x311 |>.push x312 |>.push x313 |>.push x314 |>.push x315 |>.push x316 |>.push x317 |>.push x318 |>.push x319 |>.push x320 |>.push x321 |>.push x322 |>.push x323 |>.push x324 |>.push x325 |>.push x326 |>.push x327 |>.push x328 |>.push x329 |>.push x330 |>.push x331
private def RetireSinkCL_commitBody_chunk4 (reads : List Nat) (env : Array Nat) : Array Nat :=
  let x332 := (if (env[124]! != 0) then (env[3]! % 18446744073709551616) else (reads[131]! % 18446744073709551616))
  let x333 := (if (env[126]! != 0) then (env[3]! % 18446744073709551616) else (reads[132]! % 18446744073709551616))
  let x334 := (if (env[128]! != 0) then (env[3]! % 18446744073709551616) else (reads[133]! % 18446744073709551616))
  let x335 := (if (env[130]! != 0) then (env[3]! % 18446744073709551616) else (reads[134]! % 18446744073709551616))
  let x336 := (if (reads[0]! != 0) then (((reads[5]! % 18446744073709551616) + 1) % 18446744073709551616) else (reads[5]! % 18446744073709551616))
  let x337 := (if ((reads[0]! != 0) && (env[1]! != 0)) then true else (reads[6]! != 0))
  let x338 := (if (env[0]! != 0) then false else (reads[0]! != 0))
  let x339 := (if (env[0]! != 0) then false else (env[0]! != 0))
  env |>.push x332 |>.push x333 |>.push x334 |>.push x335 |>.push x336 |>.push (if x337 then 1 else 0) |>.push (if x338 then 1 else 0) |>.push (if x339 then 1 else 0)
def RetireSinkCL_commitBody : ActionBody where
  name := "RetireSinkCL.commit"
  reads := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134]
  writes := [0, 1, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134]
  runReads := (fun reads =>
    let env := RetireSinkCL_commitBody_chunk0 reads #[]
    let env := RetireSinkCL_commitBody_chunk1 reads env
    let env := RetireSinkCL_commitBody_chunk2 reads env
    let env := RetireSinkCL_commitBody_chunk3 reads env
    let env := RetireSinkCL_commitBody_chunk4 reads env
    [(if (env[198]! != 0) then 1 else 0), (if (env[199]! != 0) then 1 else 0), (env[196]! % 18446744073709551616), (if (env[197]! != 0) then 1 else 0), (env[5]! % 4294967296), (env[7]! % 4294967296), (env[9]! % 4294967296), (env[11]! % 4294967296), (env[13]! % 4294967296), (env[15]! % 4294967296), (env[17]! % 4294967296), (env[19]! % 4294967296), (env[21]! % 4294967296), (env[23]! % 4294967296), (env[25]! % 4294967296), (env[27]! % 4294967296), (env[29]! % 4294967296), (env[31]! % 4294967296), (env[33]! % 4294967296), (env[35]! % 4294967296), (env[37]! % 4294967296), (env[39]! % 4294967296), (env[41]! % 4294967296), (env[43]! % 4294967296), (env[45]! % 4294967296), (env[47]! % 4294967296), (env[49]! % 4294967296), (env[51]! % 4294967296), (env[53]! % 4294967296), (env[55]! % 4294967296), (env[57]! % 4294967296), (env[59]! % 4294967296), (env[61]! % 4294967296), (env[63]! % 4294967296), (env[65]! % 4294967296), (env[67]! % 4294967296), (env[69]! % 4294967296), (env[71]! % 4294967296), (env[73]! % 4294967296), (env[75]! % 4294967296), (env[77]! % 4294967296), (env[79]! % 4294967296), (env[81]! % 4294967296), (env[83]! % 4294967296), (env[85]! % 4294967296), (env[87]! % 4294967296), (env[89]! % 4294967296), (env[91]! % 4294967296), (env[93]! % 4294967296), (env[95]! % 4294967296), (env[97]! % 4294967296), (env[99]! % 4294967296), (env[101]! % 4294967296), (env[103]! % 4294967296), (env[105]! % 4294967296), (env[107]! % 4294967296), (env[109]! % 4294967296), (env[111]! % 4294967296), (env[113]! % 4294967296), (env[115]! % 4294967296), (env[117]! % 4294967296), (env[119]! % 4294967296), (env[121]! % 4294967296), (env[123]! % 4294967296), (env[125]! % 4294967296), (env[127]! % 4294967296), (env[129]! % 4294967296), (env[131]! % 4294967296), (env[132]! % 18446744073709551616), (env[133]! % 18446744073709551616), (env[134]! % 18446744073709551616), (env[135]! % 18446744073709551616), (env[136]! % 18446744073709551616), (env[137]! % 18446744073709551616), (env[138]! % 18446744073709551616), (env[139]! % 18446744073709551616), (env[140]! % 18446744073709551616), (env[141]! % 18446744073709551616), (env[142]! % 18446744073709551616), (env[143]! % 18446744073709551616), (env[144]! % 18446744073709551616), (env[145]! % 18446744073709551616), (env[146]! % 18446744073709551616), (env[147]! % 18446744073709551616), (env[148]! % 18446744073709551616), (env[149]! % 18446744073709551616), (env[150]! % 18446744073709551616), (env[151]! % 18446744073709551616), (env[152]! % 18446744073709551616), (env[153]! % 18446744073709551616), (env[154]! % 18446744073709551616), (env[155]! % 18446744073709551616), (env[156]! % 18446744073709551616), (env[157]! % 18446744073709551616), (env[158]! % 18446744073709551616), (env[159]! % 18446744073709551616), (env[160]! % 18446744073709551616), (env[161]! % 18446744073709551616), (env[162]! % 18446744073709551616), (env[163]! % 18446744073709551616), (env[164]! % 18446744073709551616), (env[165]! % 18446744073709551616), (env[166]! % 18446744073709551616), (env[167]! % 18446744073709551616), (env[168]! % 18446744073709551616), (env[169]! % 18446744073709551616), (env[170]! % 18446744073709551616), (env[171]! % 18446744073709551616), (env[172]! % 18446744073709551616), (env[173]! % 18446744073709551616), (env[174]! % 18446744073709551616), (env[175]! % 18446744073709551616), (env[176]! % 18446744073709551616), (env[177]! % 18446744073709551616), (env[178]! % 18446744073709551616), (env[179]! % 18446744073709551616), (env[180]! % 18446744073709551616), (env[181]! % 18446744073709551616), (env[182]! % 18446744073709551616), (env[183]! % 18446744073709551616), (env[184]! % 18446744073709551616), (env[185]! % 18446744073709551616), (env[186]! % 18446744073709551616), (env[187]! % 18446744073709551616), (env[188]! % 18446744073709551616), (env[189]! % 18446744073709551616), (env[190]! % 18446744073709551616), (env[191]! % 18446744073709551616), (env[192]! % 18446744073709551616), (env[193]! % 18446744073709551616), (env[194]! % 18446744073709551616), (env[195]! % 18446744073709551616)])
def RetireSinkCL_actionBodies : List ActionBody := [
  { name := "testbench(RetireSinkCL.recv)",
    reads := [0, 1, 2, 3, 4, 135, 136, 137, 138],
    writes := [0, 1, 2, 3, 4],
    runReads := (fun reads =>
    let x340 := (reads[8]! != 0)
    let x341 := (reads[6]! % 4294967296)
    let x342 := (reads[7]! % 18446744073709551616)
    let x343 := (if (reads[5]! != 0) then true else (reads[0]! != 0))
    let x344 := (if (reads[5]! != 0) then false else (reads[1]! != 0))
    let x345 := (if (reads[5]! != 0) then x340 else (reads[4]! != 0))
    let x346 := (if (reads[5]! != 0) then x341 else (reads[2]! % 4294967296))
    let x347 := (if (reads[5]! != 0) then x342 else (reads[3]! % 18446744073709551616))
    [(if x343 then 1 else 0), (if x344 then 1 else 0), x346, x347, (if x345 then 1 else 0)]) },
  { name := "testbench(RetireSinkCL.retired_count)",
    reads := [5, 139],
    writes := [140],
    runReads := (fun reads =>
    [(if (reads[1]! != 0) then (reads[0]! % 18446744073709551616) else 0)]) },
]
def RetireSinkCL_summaries : List (String × Summary) :=
  RetireSinkCL_actionBodies.map fun b => (b.name, b.summary)
def RetireSinkCL_edgeComplete : Bool :=
  edgeCompleteBool RetireSinkCL_actionBodies RetireSinkCL_edges
theorem RetireSinkCL_edgeComplete_true : RetireSinkCL_edgeComplete = true := by decide
/-- Hypothesis-free schedule invariance: derived
summaries are sound by construction and edge
completeness is decidably checked. -/
theorem RetireSinkCL_schedule_invariant
    {o₁ o₂ : List Nat}
    (h₁ : isLinearExtension (RetireSinkCL_actionBodies.map ActionBody.toAction) RetireSinkCL_edges o₁)
    (h₂ : isLinearExtension (RetireSinkCL_actionBodies.map ActionBody.toAction) RetireSinkCL_edges o₂)
    (s : Nat → Nat) :
    SameOutcome (match RetireSinkCL_commitBody.toAction.run s with | .ok s' => execSchedule (RetireSinkCL_actionBodies.map ActionBody.toAction) o₁ s' | .error f => .error f)
      (match RetireSinkCL_commitBody.toAction.run s with | .ok s' => execSchedule (RetireSinkCL_actionBodies.map ActionBody.toAction) o₂ s' | .error f => .error f) :=
  bodies_invariant RetireSinkCL_commitBody RetireSinkCL_actionBodies RetireSinkCL_edges RetireSinkCL_edgeComplete_true h₁ h₂ s
def comp_RetireSinkCL : CorpusComp where
  name := "RetireSinkCL"
  init := RetireSinkCL_init
  step := RetireSinkCL_step
  stateNames := ["req.valid", "req.consumed", "req.payload.pc", "req.payload.result", "req.payload.halt", "count", "halted", "log_pc[0]", "log_pc[1]", "log_pc[2]", "log_pc[3]", "log_pc[4]", "log_pc[5]", "log_pc[6]", "log_pc[7]", "log_pc[8]", "log_pc[9]", "log_pc[10]", "log_pc[11]", "log_pc[12]", "log_pc[13]", "log_pc[14]", "log_pc[15]", "log_pc[16]", "log_pc[17]", "log_pc[18]", "log_pc[19]", "log_pc[20]", "log_pc[21]", "log_pc[22]", "log_pc[23]", "log_pc[24]", "log_pc[25]", "log_pc[26]", "log_pc[27]", "log_pc[28]", "log_pc[29]", "log_pc[30]", "log_pc[31]", "log_pc[32]", "log_pc[33]", "log_pc[34]", "log_pc[35]", "log_pc[36]", "log_pc[37]", "log_pc[38]", "log_pc[39]", "log_pc[40]", "log_pc[41]", "log_pc[42]", "log_pc[43]", "log_pc[44]", "log_pc[45]", "log_pc[46]", "log_pc[47]", "log_pc[48]", "log_pc[49]", "log_pc[50]", "log_pc[51]", "log_pc[52]", "log_pc[53]", "log_pc[54]", "log_pc[55]", "log_pc[56]", "log_pc[57]", "log_pc[58]", "log_pc[59]", "log_pc[60]", "log_pc[61]", "log_pc[62]", "log_pc[63]", "log_result[0]", "log_result[1]", "log_result[2]", "log_result[3]", "log_result[4]", "log_result[5]", "log_result[6]", "log_result[7]", "log_result[8]", "log_result[9]", "log_result[10]", "log_result[11]", "log_result[12]", "log_result[13]", "log_result[14]", "log_result[15]", "log_result[16]", "log_result[17]", "log_result[18]", "log_result[19]", "log_result[20]", "log_result[21]", "log_result[22]", "log_result[23]", "log_result[24]", "log_result[25]", "log_result[26]", "log_result[27]", "log_result[28]", "log_result[29]", "log_result[30]", "log_result[31]", "log_result[32]", "log_result[33]", "log_result[34]", "log_result[35]", "log_result[36]", "log_result[37]", "log_result[38]", "log_result[39]", "log_result[40]", "log_result[41]", "log_result[42]", "log_result[43]", "log_result[44]", "log_result[45]", "log_result[46]", "log_result[47]", "log_result[48]", "log_result[49]", "log_result[50]", "log_result[51]", "log_result[52]", "log_result[53]", "log_result[54]", "log_result[55]", "log_result[56]", "log_result[57]", "log_result[58]", "log_result[59]", "log_result[60]", "log_result[61]", "log_result[62]", "log_result[63]"]
  inputNames := ["recv_called", "recv_arg0.pc", "recv_arg0.result", "recv_arg0.halt", "retired_count_called"]
  outputNames := ["retired_count_ret"]
  obligationNames := ["oob", "overflow", "slot-lifecycle"]
  leaves := RetireSinkCL_leaves
  summaries := RetireSinkCL_summaries
  actions := RetireSinkCL_actions
  edges := RetireSinkCL_edges
  order := RetireSinkCL_order
  commitBody := RetireSinkCL_commitBody
  actionBodies := RetireSinkCL_actionBodies
  extSize := 141
  scheduleTabled := none

end RatchetFormalLean.Corpus
