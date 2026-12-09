import Spec.Insns
import Proof.Built.lean_farms

/-! Each instruction of lean_farms.so, decoded one at a time for `simp` (scripts/built-gen.mjs; the kernel decodes each
word with `Spec.decode`, the generator's own decoding is only the right-hand side it has to agree with). -/

namespace Spec.Built

theorem lean_farms_size : lean_farms.code.size = 2029 := by decide +kernel

@[simp high] theorem lean_farms_0 : lean_farms.insns.getD 0 .bad = .store 8 10 (.reg 1) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1 : lean_farms.insns.getD 1 .bad = .load 8 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2 : lean_farms.insns.getD 2 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_3 : lean_farms.insns.getD 3 .bad = .jmp true 0xa0 0 (.imm 0x8) 194 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_4 : lean_farms.insns.getD 4 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_5 : lean_farms.insns.getD 5 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_6 : lean_farms.insns.getD 6 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_7 : lean_farms.insns.getD 7 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_8 : lean_farms.insns.getD 8 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_9 : lean_farms.insns.getD 9 .bad = .store 8 10 (.reg 0) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_10 : lean_farms.insns.getD 10 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_11 : lean_farms.insns.getD 11 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_12 : lean_farms.insns.getD 12 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_13 : lean_farms.insns.getD 13 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_14 : lean_farms.insns.getD 14 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_15 : lean_farms.insns.getD 15 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_16 : lean_farms.insns.getD 16 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_17 : lean_farms.insns.getD 17 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_18 : lean_farms.insns.getD 18 .bad = .alu true 0xb0 8 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_19 : lean_farms.insns.getD 19 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_20 : lean_farms.insns.getD 20 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_21 : lean_farms.insns.getD 21 .bad = .alu true 0xb0 6 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_22 : lean_farms.insns.getD 22 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_23 : lean_farms.insns.getD 23 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_24 : lean_farms.insns.getD 24 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_25 : lean_farms.insns.getD 25 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_26 : lean_farms.insns.getD 26 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_27 : lean_farms.insns.getD 27 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_28 : lean_farms.insns.getD 28 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_29 : lean_farms.insns.getD 29 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_30 : lean_farms.insns.getD 30 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_31 : lean_farms.insns.getD 31 .bad = .load 8 2 10 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_32 : lean_farms.insns.getD 32 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_33 : lean_farms.insns.getD 33 .bad = .alu true 0xb0 9 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_34 : lean_farms.insns.getD 34 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_35 : lean_farms.insns.getD 35 .bad = .jmp true 0x10 7 (.imm 0x0) 42 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_36 : lean_farms.insns.getD 36 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_37 : lean_farms.insns.getD 37 .bad = .call 197 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_38 : lean_farms.insns.getD 38 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_39 : lean_farms.insns.getD 39 .bad = .alu true 0x0 7 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_40 : lean_farms.insns.getD 40 .bad = .alu true 0xb0 9 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_41 : lean_farms.insns.getD 41 .bad = .ja 35 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_42 : lean_farms.insns.getD 42 .bad = .load 8 7 9 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_43 : lean_farms.insns.getD 43 .bad = .load 8 1 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_44 : lean_farms.insns.getD 44 .bad = .load 1 1 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_45 : lean_farms.insns.getD 45 .bad = .jmp true 0x10 1 (.imm 0xff) 49 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_46 : lean_farms.insns.getD 46 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_47 : lean_farms.insns.getD 47 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_48 : lean_farms.insns.getD 48 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_49 : lean_farms.insns.getD 49 .bad = .load 8 1 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_50 : lean_farms.insns.getD 50 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_51 : lean_farms.insns.getD 51 .bad = .jmp true 0x10 1 (.imm 0xff) 55 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_52 : lean_farms.insns.getD 52 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_53 : lean_farms.insns.getD 53 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_54 : lean_farms.insns.getD 54 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_55 : lean_farms.insns.getD 55 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_56 : lean_farms.insns.getD 56 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_57 : lean_farms.insns.getD 57 .bad = .jmp true 0x10 1 (.imm 0xff) 61 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_58 : lean_farms.insns.getD 58 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_59 : lean_farms.insns.getD 59 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_60 : lean_farms.insns.getD 60 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_61 : lean_farms.insns.getD 61 .bad = .load 8 1 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_62 : lean_farms.insns.getD 62 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_63 : lean_farms.insns.getD 63 .bad = .jmp true 0x10 1 (.imm 0xff) 67 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_64 : lean_farms.insns.getD 64 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_65 : lean_farms.insns.getD 65 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_66 : lean_farms.insns.getD 66 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_67 : lean_farms.insns.getD 67 .bad = .load 1 1 8 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_68 : lean_farms.insns.getD 68 .bad = .jmp true 0x10 1 (.imm 0xff) 72 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_69 : lean_farms.insns.getD 69 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_70 : lean_farms.insns.getD 70 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_71 : lean_farms.insns.getD 71 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_72 : lean_farms.insns.getD 72 .bad = .load 1 1 6 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_73 : lean_farms.insns.getD 73 .bad = .jmp true 0x10 1 (.imm 0xff) 77 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_74 : lean_farms.insns.getD 74 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_75 : lean_farms.insns.getD 75 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_76 : lean_farms.insns.getD 76 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_77 : lean_farms.insns.getD 77 .bad = .load 8 1 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_78 : lean_farms.insns.getD 78 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_79 : lean_farms.insns.getD 79 .bad = .jmp true 0x10 1 (.imm 0xff) 83 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_80 : lean_farms.insns.getD 80 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_81 : lean_farms.insns.getD 81 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_82 : lean_farms.insns.getD 82 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_83 : lean_farms.insns.getD 83 .bad = .load 8 1 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_84 : lean_farms.insns.getD 84 .bad = .load 1 1 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_85 : lean_farms.insns.getD 85 .bad = .jmp true 0x10 1 (.imm 0xff) 89 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_86 : lean_farms.insns.getD 86 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_87 : lean_farms.insns.getD 87 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_88 : lean_farms.insns.getD 88 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_89 : lean_farms.insns.getD 89 .bad = .jmp true 0x30 7 (.imm 0x1) 93 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_90 : lean_farms.insns.getD 90 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_91 : lean_farms.insns.getD 91 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_92 : lean_farms.insns.getD 92 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_93 : lean_farms.insns.getD 93 .bad = .alu true 0xb0 0 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_94 : lean_farms.insns.getD 94 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_95 : lean_farms.insns.getD 95 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_96 : lean_farms.insns.getD 96 .bad = .alu true 0x0 0 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_97 : lean_farms.insns.getD 97 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_98 : lean_farms.insns.getD 98 .bad = .load 1 1 9 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_99 : lean_farms.insns.getD 99 .bad = .jmp true 0x10 1 (.imm 0x0) 169 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_100 : lean_farms.insns.getD 100 .bad = .jmp true 0x10 1 (.imm 0x1) 148 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_101 : lean_farms.insns.getD 101 .bad = .jmp true 0x10 1 (.imm 0x2) 127 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_102 : lean_farms.insns.getD 102 .bad = .jmp true 0x10 1 (.imm 0x3) 106 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_103 : lean_farms.insns.getD 103 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_104 : lean_farms.insns.getD 104 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_105 : lean_farms.insns.getD 105 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_106 : lean_farms.insns.getD 106 .bad = .jmp true 0x10 7 (.imm 0x1) 110 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_107 : lean_farms.insns.getD 107 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_108 : lean_farms.insns.getD 108 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_109 : lean_farms.insns.getD 109 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_110 : lean_farms.insns.getD 110 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_111 : lean_farms.insns.getD 111 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_112 : lean_farms.insns.getD 112 .bad = .store 8 10 (.reg 8) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_113 : lean_farms.insns.getD 113 .bad = .store 8 10 (.reg 6) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_114 : lean_farms.insns.getD 114 .bad = .load 8 0 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_115 : lean_farms.insns.getD 115 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_116 : lean_farms.insns.getD 116 .bad = .load 8 0 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_117 : lean_farms.insns.getD 117 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_118 : lean_farms.insns.getD 118 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_119 : lean_farms.insns.getD 119 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_120 : lean_farms.insns.getD 120 .bad = .load 8 2 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_121 : lean_farms.insns.getD 121 .bad = .load 8 3 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_122 : lean_farms.insns.getD 122 .bad = .load 8 4 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_123 : lean_farms.insns.getD 123 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_124 : lean_farms.insns.getD 124 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_125 : lean_farms.insns.getD 125 .bad = .call 445 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_126 : lean_farms.insns.getD 126 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_127 : lean_farms.insns.getD 127 .bad = .jmp true 0x10 7 (.imm 0x1) 131 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_128 : lean_farms.insns.getD 128 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_129 : lean_farms.insns.getD 129 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_130 : lean_farms.insns.getD 130 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_131 : lean_farms.insns.getD 131 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_132 : lean_farms.insns.getD 132 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_133 : lean_farms.insns.getD 133 .bad = .store 8 10 (.reg 8) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_134 : lean_farms.insns.getD 134 .bad = .store 8 10 (.reg 6) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_135 : lean_farms.insns.getD 135 .bad = .load 8 0 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_136 : lean_farms.insns.getD 136 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_137 : lean_farms.insns.getD 137 .bad = .load 8 0 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_138 : lean_farms.insns.getD 138 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_139 : lean_farms.insns.getD 139 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_140 : lean_farms.insns.getD 140 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_141 : lean_farms.insns.getD 141 .bad = .load 8 2 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_142 : lean_farms.insns.getD 142 .bad = .load 8 3 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_143 : lean_farms.insns.getD 143 .bad = .load 8 4 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_144 : lean_farms.insns.getD 144 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_145 : lean_farms.insns.getD 145 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_146 : lean_farms.insns.getD 146 .bad = .call 736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_147 : lean_farms.insns.getD 147 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_148 : lean_farms.insns.getD 148 .bad = .jmp true 0x10 7 (.imm 0x9) 152 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_149 : lean_farms.insns.getD 149 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_150 : lean_farms.insns.getD 150 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_151 : lean_farms.insns.getD 151 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_152 : lean_farms.insns.getD 152 .bad = .load 8 1 9 0x9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_153 : lean_farms.insns.getD 153 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_154 : lean_farms.insns.getD 154 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_155 : lean_farms.insns.getD 155 .bad = .store 8 10 (.reg 8) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_156 : lean_farms.insns.getD 156 .bad = .store 8 10 (.reg 6) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_157 : lean_farms.insns.getD 157 .bad = .load 8 0 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_158 : lean_farms.insns.getD 158 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_159 : lean_farms.insns.getD 159 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_160 : lean_farms.insns.getD 160 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_161 : lean_farms.insns.getD 161 .bad = .store 8 10 (.reg 1) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_162 : lean_farms.insns.getD 162 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_163 : lean_farms.insns.getD 163 .bad = .load 8 3 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_164 : lean_farms.insns.getD 164 .bad = .load 8 4 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_165 : lean_farms.insns.getD 165 .bad = .alu true 0xb0 5 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_166 : lean_farms.insns.getD 166 .bad = .load 8 2 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_167 : lean_farms.insns.getD 167 .bad = .call 1073 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_168 : lean_farms.insns.getD 168 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_169 : lean_farms.insns.getD 169 .bad = .jmp true 0x10 7 (.imm 0x1a) 173 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_170 : lean_farms.insns.getD 170 .bad = .lddw 1 0x300000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_171 : lean_farms.insns.getD 171 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_172 : lean_farms.insns.getD 172 .bad = .ja 192 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_173 : lean_farms.insns.getD 173 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_174 : lean_farms.insns.getD 174 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_175 : lean_farms.insns.getD 175 .bad = .store 8 10 (.reg 8) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_176 : lean_farms.insns.getD 176 .bad = .store 8 10 (.reg 6) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_177 : lean_farms.insns.getD 177 .bad = .load 8 0 10 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_178 : lean_farms.insns.getD 178 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_179 : lean_farms.insns.getD 179 .bad = .load 8 0 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_180 : lean_farms.insns.getD 180 .bad = .store 8 10 (.reg 0) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_181 : lean_farms.insns.getD 181 .bad = .load 8 0 10 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_182 : lean_farms.insns.getD 182 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_183 : lean_farms.insns.getD 183 .bad = .load 8 0 10 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_184 : lean_farms.insns.getD 184 .bad = .store 8 10 (.reg 0) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_185 : lean_farms.insns.getD 185 .bad = .load 8 2 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_186 : lean_farms.insns.getD 186 .bad = .load 8 3 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_187 : lean_farms.insns.getD 187 .bad = .load 8 4 10 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_188 : lean_farms.insns.getD 188 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_189 : lean_farms.insns.getD 189 .bad = .load 8 1 10 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_190 : lean_farms.insns.getD 190 .bad = .call 1792 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_191 : lean_farms.insns.getD 191 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_192 : lean_farms.insns.getD 192 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_193 : lean_farms.insns.getD 193 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_194 : lean_farms.insns.getD 194 .bad = .lddw 0 0xb00000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_195 : lean_farms.insns.getD 195 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_196 : lean_farms.insns.getD 196 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_197 : lean_farms.insns.getD 197 .bad = .load 1 2 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_198 : lean_farms.insns.getD 198 .bad = .jmp true 0x10 2 (.imm 0xff) 203 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_199 : lean_farms.insns.getD 199 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_200 : lean_farms.insns.getD 200 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_201 : lean_farms.insns.getD 201 .bad = .alu true 0xb0 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_202 : lean_farms.insns.getD 202 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_203 : lean_farms.insns.getD 203 .bad = .load 8 2 1 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_204 : lean_farms.insns.getD 204 .bad = .alu true 0x0 2 (.imm 0x2867) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_205 : lean_farms.insns.getD 205 .bad = .alu true 0x50 2 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_206 : lean_farms.insns.getD 206 .bad = .alu true 0x0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_207 : lean_farms.insns.getD 207 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_208 : lean_farms.insns.getD 208 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_209 : lean_farms.insns.getD 209 .bad = .load 8 3 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_210 : lean_farms.insns.getD 210 .bad = .load 8 4 2 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_211 : lean_farms.insns.getD 211 .bad = .alu true 0xb0 5 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_212 : lean_farms.insns.getD 212 .bad = .jmp true 0x10 3 (.reg 4) 214 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_213 : lean_farms.insns.getD 213 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_214 : lean_farms.insns.getD 214 .bad = .jmp true 0x10 3 (.reg 4) 217 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_215 : lean_farms.insns.getD 215 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_216 : lean_farms.insns.getD 216 .bad = .ja 233 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_217 : lean_farms.insns.getD 217 .bad = .load 8 3 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_218 : lean_farms.insns.getD 218 .bad = .load 8 4 2 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_219 : lean_farms.insns.getD 219 .bad = .jmp true 0x10 3 (.reg 4) 222 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_220 : lean_farms.insns.getD 220 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_221 : lean_farms.insns.getD 221 .bad = .ja 233 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_222 : lean_farms.insns.getD 222 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_223 : lean_farms.insns.getD 223 .bad = .load 8 4 2 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_224 : lean_farms.insns.getD 224 .bad = .jmp true 0x10 3 (.reg 4) 227 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_225 : lean_farms.insns.getD 225 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_226 : lean_farms.insns.getD 226 .bad = .ja 233 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_227 : lean_farms.insns.getD 227 .bad = .load 8 1 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_228 : lean_farms.insns.getD 228 .bad = .load 8 2 2 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_229 : lean_farms.insns.getD 229 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_230 : lean_farms.insns.getD 230 .bad = .jmp true 0x10 1 (.reg 2) 232 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_231 : lean_farms.insns.getD 231 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_232 : lean_farms.insns.getD 232 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_233 : lean_farms.insns.getD 233 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_234 : lean_farms.insns.getD 234 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_235 : lean_farms.insns.getD 235 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_236 : lean_farms.insns.getD 236 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_237 : lean_farms.insns.getD 237 .bad = .jmp true 0x50 1 (.imm 0x0) 241 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_238 : lean_farms.insns.getD 238 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_239 : lean_farms.insns.getD 239 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_240 : lean_farms.insns.getD 240 .bad = .ja 263 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_241 : lean_farms.insns.getD 241 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_242 : lean_farms.insns.getD 242 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_243 : lean_farms.insns.getD 243 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_244 : lean_farms.insns.getD 244 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_245 : lean_farms.insns.getD 245 .bad = .jmp true 0x10 1 (.imm 0x0) 260 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_246 : lean_farms.insns.getD 246 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_247 : lean_farms.insns.getD 247 .bad = .jmp true 0x10 1 (.imm 0x98) 251 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_248 : lean_farms.insns.getD 248 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_249 : lean_farms.insns.getD 249 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_250 : lean_farms.insns.getD 250 .bad = .ja 263 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_251 : lean_farms.insns.getD 251 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_252 : lean_farms.insns.getD 252 .bad = .lddw 5 0x3130304d5241464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_253 : lean_farms.insns.getD 253 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_254 : lean_farms.insns.getD 254 .bad = .jmp true 0x10 1 (.reg 5) 258 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_255 : lean_farms.insns.getD 255 .bad = .lddw 0 0xa00000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_256 : lean_farms.insns.getD 256 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_257 : lean_farms.insns.getD 257 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_258 : lean_farms.insns.getD 258 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_259 : lean_farms.insns.getD 259 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_260 : lean_farms.insns.getD 260 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_261 : lean_farms.insns.getD 261 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_262 : lean_farms.insns.getD 262 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_263 : lean_farms.insns.getD 263 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_264 : lean_farms.insns.getD 264 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_265 : lean_farms.insns.getD 265 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_266 : lean_farms.insns.getD 266 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_267 : lean_farms.insns.getD 267 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_268 : lean_farms.insns.getD 268 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_269 : lean_farms.insns.getD 269 .bad = .jmp true 0x50 1 (.imm 0x0) 273 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_270 : lean_farms.insns.getD 270 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_271 : lean_farms.insns.getD 271 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_272 : lean_farms.insns.getD 272 .bad = .ja 319 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_273 : lean_farms.insns.getD 273 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_274 : lean_farms.insns.getD 274 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_275 : lean_farms.insns.getD 275 .bad = .alu true 0xb0 2 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_276 : lean_farms.insns.getD 276 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_277 : lean_farms.insns.getD 277 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_278 : lean_farms.insns.getD 278 .bad = .jmp true 0x10 1 (.imm 0x0) 316 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_279 : lean_farms.insns.getD 279 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_280 : lean_farms.insns.getD 280 .bad = .jmp true 0x10 1 (.imm 0x60) 284 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_281 : lean_farms.insns.getD 281 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_282 : lean_farms.insns.getD 282 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_283 : lean_farms.insns.getD 283 .bad = .ja 319 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_284 : lean_farms.insns.getD 284 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_285 : lean_farms.insns.getD 285 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_286 : lean_farms.insns.getD 286 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_287 : lean_farms.insns.getD 287 .bad = .jmp true 0x50 1 (.reg 5) 313 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_288 : lean_farms.insns.getD 288 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_289 : lean_farms.insns.getD 289 .bad = .alu true 0x0 2 (.imm 0x60) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_290 : lean_farms.insns.getD 290 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_291 : lean_farms.insns.getD 291 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_292 : lean_farms.insns.getD 292 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_293 : lean_farms.insns.getD 293 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_294 : lean_farms.insns.getD 294 .bad = .jmp true 0x50 1 (.imm 0x0) 297 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_295 : lean_farms.insns.getD 295 .bad = .alu true 0xb0 1 (.imm 0x2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_296 : lean_farms.insns.getD 296 .bad = .ja 319 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_297 : lean_farms.insns.getD 297 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_298 : lean_farms.insns.getD 298 .bad = .alu true 0x0 2 (.imm 0x80) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_299 : lean_farms.insns.getD 299 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_300 : lean_farms.insns.getD 300 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_301 : lean_farms.insns.getD 301 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_302 : lean_farms.insns.getD 302 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_303 : lean_farms.insns.getD 303 .bad = .jmp true 0x10 1 (.imm 0x0) 311 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_304 : lean_farms.insns.getD 304 .bad = .load 1 1 8 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_305 : lean_farms.insns.getD 305 .bad = .jmp true 0x10 1 (.imm 0x0) 308 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_306 : lean_farms.insns.getD 306 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_307 : lean_farms.insns.getD 307 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_308 : lean_farms.insns.getD 308 .bad = .lddw 0 0x800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_309 : lean_farms.insns.getD 309 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_310 : lean_farms.insns.getD 310 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_311 : lean_farms.insns.getD 311 .bad = .alu true 0xb0 0 (.imm 0x3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_312 : lean_farms.insns.getD 312 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_313 : lean_farms.insns.getD 313 .bad = .lddw 0 0xa00000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_314 : lean_farms.insns.getD 314 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_315 : lean_farms.insns.getD 315 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_316 : lean_farms.insns.getD 316 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_317 : lean_farms.insns.getD 317 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_318 : lean_farms.insns.getD 318 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_319 : lean_farms.insns.getD 319 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_320 : lean_farms.insns.getD 320 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_321 : lean_farms.insns.getD 321 .bad = .load 8 2 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_322 : lean_farms.insns.getD 322 .bad = .load 8 3 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_323 : lean_farms.insns.getD 323 .bad = .load 8 4 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_324 : lean_farms.insns.getD 324 .bad = .load 8 1 1 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_325 : lean_farms.insns.getD 325 .bad = .lddw 5 0x93a165d7e1f6dd06 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_326 : lean_farms.insns.getD 326 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_327 : lean_farms.insns.getD 327 .bad = .jmp true 0x50 2 (.reg 5) 339 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_328 : lean_farms.insns.getD 328 .bad = .lddw 5 0xac79ebce46e1cbd9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_329 : lean_farms.insns.getD 329 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_330 : lean_farms.insns.getD 330 .bad = .jmp true 0x50 3 (.reg 5) 339 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_331 : lean_farms.insns.getD 331 .bad = .lddw 5 0x91375b5fed85b41c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_332 : lean_farms.insns.getD 332 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_333 : lean_farms.insns.getD 333 .bad = .jmp true 0x50 4 (.reg 5) 339 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_334 : lean_farms.insns.getD 334 .bad = .lddw 5 0xa900ff7e85f58c3a := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_335 : lean_farms.insns.getD 335 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_336 : lean_farms.insns.getD 336 .bad = .jmp true 0x50 1 (.reg 5) 339 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_337 : lean_farms.insns.getD 337 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_338 : lean_farms.insns.getD 338 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_339 : lean_farms.insns.getD 339 .bad = .lddw 0 0x700000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_340 : lean_farms.insns.getD 340 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_341 : lean_farms.insns.getD 341 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_342 : lean_farms.insns.getD 342 .bad = .load 8 3 2 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_343 : lean_farms.insns.getD 343 .bad = .load 1 4 2 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_344 : lean_farms.insns.getD 344 .bad = .load 1 5 2 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_345 : lean_farms.insns.getD 345 .bad = .load 1 6 2 0x3 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_346 : lean_farms.insns.getD 346 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_347 : lean_farms.insns.getD 347 .bad = .alu true 0x0 7 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_348 : lean_farms.insns.getD 348 .bad = .store 8 1 (.reg 7) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_349 : lean_farms.insns.getD 349 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_350 : lean_farms.insns.getD 350 .bad = .alu true 0x0 7 (.imm 0x48) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_351 : lean_farms.insns.getD 351 .bad = .store 8 1 (.reg 7) 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_352 : lean_farms.insns.getD 352 .bad = .store 8 1 (.reg 3) 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_353 : lean_farms.insns.getD 353 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_354 : lean_farms.insns.getD 354 .bad = .alu true 0x0 3 (.imm 0x58) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_355 : lean_farms.insns.getD 355 .bad = .store 8 1 (.reg 3) 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_356 : lean_farms.insns.getD 356 .bad = .alu true 0x0 2 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_357 : lean_farms.insns.getD 357 .bad = .store 8 1 (.reg 2) 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_358 : lean_farms.insns.getD 358 .bad = .store 8 1 (.imm 0x0) 0x28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_359 : lean_farms.insns.getD 359 .bad = .store 1 1 (.reg 4) 0x30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_360 : lean_farms.insns.getD 360 .bad = .store 1 1 (.reg 5) 0x31 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_361 : lean_farms.insns.getD 361 .bad = .store 1 1 (.reg 6) 0x32 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_362 : lean_farms.insns.getD 362 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_363 : lean_farms.insns.getD 363 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_364 : lean_farms.insns.getD 364 .bad = .store 8 10 (.reg 1) 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_365 : lean_farms.insns.getD 365 .bad = .alu true 0xb0 7 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_366 : lean_farms.insns.getD 366 .bad = .load 8 1 2 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_367 : lean_farms.insns.getD 367 .bad = .load 8 8 2 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_368 : lean_farms.insns.getD 368 .bad = .load 8 9 2 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_369 : lean_farms.insns.getD 369 .bad = .load 8 6 2 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_370 : lean_farms.insns.getD 370 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_371 : lean_farms.insns.getD 371 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffea8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_372 : lean_farms.insns.getD 372 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_373 : lean_farms.insns.getD 373 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_374 : lean_farms.insns.getD 374 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffed0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_375 : lean_farms.insns.getD 375 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_376 : lean_farms.insns.getD 376 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_377 : lean_farms.insns.getD 377 .bad = .alu true 0x0 0 (.imm 0xffffffffffffff10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_378 : lean_farms.insns.getD 378 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_379 : lean_farms.insns.getD 379 .bad = .alu true 0xb0 0 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_380 : lean_farms.insns.getD 380 .bad = .alu true 0x0 0 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_381 : lean_farms.insns.getD 381 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_382 : lean_farms.insns.getD 382 .bad = .store 1 10 (.imm 0xc) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_383 : lean_farms.insns.getD 383 .bad = .store 8 10 (.reg 3) 0xfffffffffffffff1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_384 : lean_farms.insns.getD 384 .bad = .store 1 10 (.reg 4) 0xfffffffffffffff9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_385 : lean_farms.insns.getD 385 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_386 : lean_farms.insns.getD 386 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_387 : lean_farms.insns.getD 387 .bad = .store 8 10 (.reg 2) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_388 : lean_farms.insns.getD 388 .bad = .store 1 10 (.imm 0x1) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_389 : lean_farms.insns.getD 389 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffed9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_390 : lean_farms.insns.getD 390 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_391 : lean_farms.insns.getD 391 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_392 : lean_farms.insns.getD 392 .bad = .store 8 10 (.reg 2) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_393 : lean_farms.insns.getD 393 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_394 : lean_farms.insns.getD 394 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffee9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_395 : lean_farms.insns.getD 395 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_396 : lean_farms.insns.getD 396 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_397 : lean_farms.insns.getD 397 .bad = .store 8 10 (.reg 2) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_398 : lean_farms.insns.getD 398 .bad = .store 1 10 (.imm 0x1) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_399 : lean_farms.insns.getD 399 .bad = .store 1 10 (.imm 0x0) 0xfffffffffffffef9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_400 : lean_farms.insns.getD 400 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_401 : lean_farms.insns.getD 401 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_402 : lean_farms.insns.getD 402 .bad = .store 8 10 (.reg 2) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_403 : lean_farms.insns.getD 403 .bad = .store 1 10 (.imm 0x0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_404 : lean_farms.insns.getD 404 .bad = .store 1 10 (.imm 0x1) 0xffffffffffffff09 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_405 : lean_farms.insns.getD 405 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_406 : lean_farms.insns.getD 406 .bad = .load 8 1 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_407 : lean_farms.insns.getD 407 .bad = .call 342 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_408 : lean_farms.insns.getD 408 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_409 : lean_farms.insns.getD 409 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_410 : lean_farms.insns.getD 410 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_411 : lean_farms.insns.getD 411 .bad = .call 342 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_412 : lean_farms.insns.getD 412 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_413 : lean_farms.insns.getD 413 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_414 : lean_farms.insns.getD 414 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_415 : lean_farms.insns.getD 415 .bad = .call 342 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_416 : lean_farms.insns.getD 416 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_417 : lean_farms.insns.getD 417 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_418 : lean_farms.insns.getD 418 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_419 : lean_farms.insns.getD 419 .bad = .call 342 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_420 : lean_farms.insns.getD 420 .bad = .load 8 1 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_421 : lean_farms.insns.getD 421 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_422 : lean_farms.insns.getD 422 .bad = .store 8 10 (.reg 1) 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_423 : lean_farms.insns.getD 423 .bad = .load 8 0 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_424 : lean_farms.insns.getD 424 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_425 : lean_farms.insns.getD 425 .bad = .store 8 10 (.imm 0x4) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_426 : lean_farms.insns.getD 426 .bad = .load 8 0 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_427 : lean_farms.insns.getD 427 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_428 : lean_farms.insns.getD 428 .bad = .store 8 10 (.imm 0xa) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_429 : lean_farms.insns.getD 429 .bad = .jmp true 0x10 7 (.imm 0x0) 432 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_430 : lean_farms.insns.getD 430 .bad = .alu true 0xb0 1 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_431 : lean_farms.insns.getD 431 .bad = .ja 433 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_432 : lean_farms.insns.getD 432 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_433 : lean_farms.insns.getD 433 .bad = .load 8 2 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_434 : lean_farms.insns.getD 434 .bad = .alu true 0xb0 3 (.imm 0x4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_435 : lean_farms.insns.getD 435 .bad = .alu true 0xb0 4 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_436 : lean_farms.insns.getD 436 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_437 : lean_farms.insns.getD 437 .bad = .load 8 1 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_438 : lean_farms.insns.getD 438 .bad = .syscall 0xa22b9c85 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_439 : lean_farms.insns.getD 439 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_440 : lean_farms.insns.getD 440 .bad = .jmp true 0x10 1 (.imm 0x0) 443 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_441 : lean_farms.insns.getD 441 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_442 : lean_farms.insns.getD 442 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_443 : lean_farms.insns.getD 443 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_444 : lean_farms.insns.getD 444 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_445 : lean_farms.insns.getD 445 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_446 : lean_farms.insns.getD 446 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_447 : lean_farms.insns.getD 447 .bad = .store 8 10 (.reg 3) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_448 : lean_farms.insns.getD 448 .bad = .store 8 10 (.reg 4) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_449 : lean_farms.insns.getD 449 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_450 : lean_farms.insns.getD 450 .bad = .load 8 8 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_451 : lean_farms.insns.getD 451 .bad = .load 8 0 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_452 : lean_farms.insns.getD 452 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_453 : lean_farms.insns.getD 453 .bad = .load 8 0 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_454 : lean_farms.insns.getD 454 .bad = .store 8 10 (.reg 0) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_455 : lean_farms.insns.getD 455 .bad = .load 8 0 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_456 : lean_farms.insns.getD 456 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_457 : lean_farms.insns.getD 457 .bad = .load 8 9 1 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_458 : lean_farms.insns.getD 458 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_459 : lean_farms.insns.getD 459 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_460 : lean_farms.insns.getD 460 .bad = .call 235 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_461 : lean_farms.insns.getD 461 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_462 : lean_farms.insns.getD 462 .bad = .jmp true 0x50 1 (.imm 0x0) 538 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_463 : lean_farms.insns.getD 463 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_464 : lean_farms.insns.getD 464 .bad = .alu true 0x0 2 (.imm 0x68) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_465 : lean_farms.insns.getD 465 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_466 : lean_farms.insns.getD 466 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_467 : lean_farms.insns.getD 467 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_468 : lean_farms.insns.getD 468 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_469 : lean_farms.insns.getD 469 .bad = .jmp true 0x10 1 (.imm 0x0) 536 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_470 : lean_farms.insns.getD 470 .bad = .load 8 1 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_471 : lean_farms.insns.getD 471 .bad = .load 8 1 1 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_472 : lean_farms.insns.getD 472 .bad = .jmp true 0x50 1 (.imm 0xa5) 533 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_473 : lean_farms.insns.getD 473 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_474 : lean_farms.insns.getD 474 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_475 : lean_farms.insns.getD 475 .bad = .load 8 3 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_476 : lean_farms.insns.getD 476 .bad = .alu true 0xb0 4 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_477 : lean_farms.insns.getD 477 .bad = .call 265 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_478 : lean_farms.insns.getD 478 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_479 : lean_farms.insns.getD 479 .bad = .jmp true 0x50 1 (.imm 0x0) 538 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_480 : lean_farms.insns.getD 480 .bad = .load 8 9 7 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_481 : lean_farms.insns.getD 481 .bad = .load 1 0 6 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_482 : lean_farms.insns.getD 482 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_483 : lean_farms.insns.getD 483 .bad = .load 8 1 6 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_484 : lean_farms.insns.getD 484 .bad = .load 8 0 10 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_485 : lean_farms.insns.getD 485 .bad = .load 1 0 0 0x84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_486 : lean_farms.insns.getD 486 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_487 : lean_farms.insns.getD 487 .bad = .jmp true 0x20 9 (.reg 1) 530 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_488 : lean_farms.insns.getD 488 .bad = .alu true 0x10 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_489 : lean_farms.insns.getD 489 .bad = .store 8 6 (.reg 1) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_490 : lean_farms.insns.getD 490 .bad = .store 8 7 (.imm 0x0) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_491 : lean_farms.insns.getD 491 .bad = .load 8 1 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_492 : lean_farms.insns.getD 492 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_493 : lean_farms.insns.getD 493 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_494 : lean_farms.insns.getD 494 .bad = .jmp true 0x50 1 (.imm 0x0) 538 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_495 : lean_farms.insns.getD 495 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_496 : lean_farms.insns.getD 496 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff98) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_497 : lean_farms.insns.getD 497 .bad = .store 8 10 (.reg 8) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_498 : lean_farms.insns.getD 498 .bad = .load 8 0 10 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_499 : lean_farms.insns.getD 499 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_500 : lean_farms.insns.getD 500 .bad = .load 8 0 10 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_501 : lean_farms.insns.getD 501 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_502 : lean_farms.insns.getD 502 .bad = .load 8 0 10 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_503 : lean_farms.insns.getD 503 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_504 : lean_farms.insns.getD 504 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_505 : lean_farms.insns.getD 505 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_506 : lean_farms.insns.getD 506 .bad = .store 4 10 (.imm 0x6d726166) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_507 : lean_farms.insns.getD 507 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_508 : lean_farms.insns.getD 508 .bad = .alu true 0x0 3 (.imm 0xffffffffffffffbc) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_509 : lean_farms.insns.getD 509 .bad = .load 8 0 10 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_510 : lean_farms.insns.getD 510 .bad = .store 1 10 (.reg 0) 0xffffffffffffffbc := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_511 : lean_farms.insns.getD 511 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_512 : lean_farms.insns.getD 512 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffc0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_513 : lean_farms.insns.getD 513 .bad = .store 8 10 (.reg 1) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_514 : lean_farms.insns.getD 514 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_515 : lean_farms.insns.getD 515 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_516 : lean_farms.insns.getD 516 .bad = .store 8 10 (.reg 6) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_517 : lean_farms.insns.getD 517 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_518 : lean_farms.insns.getD 518 .bad = .store 8 10 (.reg 3) 0xffffffffffffffe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_519 : lean_farms.insns.getD 519 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_520 : lean_farms.insns.getD 520 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_521 : lean_farms.insns.getD 521 .bad = .alu true 0x0 1 (.imm 0xfffffffffffffff0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_522 : lean_farms.insns.getD 522 .bad = .store 8 10 (.reg 4) 0xfffffffffffffff0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_523 : lean_farms.insns.getD 523 .bad = .store 8 10 (.imm 0x3) 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_524 : lean_farms.insns.getD 524 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_525 : lean_farms.insns.getD 525 .bad = .load 8 4 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_526 : lean_farms.insns.getD 526 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_527 : lean_farms.insns.getD 527 .bad = .load 8 1 10 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_528 : lean_farms.insns.getD 528 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_529 : lean_farms.insns.getD 529 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_530 : lean_farms.insns.getD 530 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_531 : lean_farms.insns.getD 531 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_532 : lean_farms.insns.getD 532 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_533 : lean_farms.insns.getD 533 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_534 : lean_farms.insns.getD 534 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_535 : lean_farms.insns.getD 535 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_536 : lean_farms.insns.getD 536 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_537 : lean_farms.insns.getD 537 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_538 : lean_farms.insns.getD 538 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_539 : lean_farms.insns.getD 539 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_540 : lean_farms.insns.getD 540 .bad = .jmp true 0x50 5 (.imm 0x0) 543 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_541 : lean_farms.insns.getD 541 .bad = .alu true 0xb0 1 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_542 : lean_farms.insns.getD 542 .bad = .ja 561 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_543 : lean_farms.insns.getD 543 .bad = .alu true 0xb0 6 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_544 : lean_farms.insns.getD 544 .bad = .alu true 0x70 6 (.imm 0x3f) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_545 : lean_farms.insns.getD 545 .bad = .alu true 0xb0 7 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_546 : lean_farms.insns.getD 546 .bad = .alu true 0x70 7 (.imm 0x3f) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_547 : lean_farms.insns.getD 547 .bad = .alu true 0x60 1 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_548 : lean_farms.insns.getD 548 .bad = .alu true 0x40 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_549 : lean_farms.insns.getD 549 .bad = .alu true 0x60 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_550 : lean_farms.insns.getD 550 .bad = .alu true 0x60 3 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_551 : lean_farms.insns.getD 551 .bad = .jmp true 0x50 7 (.imm 0x0) 557 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_552 : lean_farms.insns.getD 552 .bad = .jmp true 0xb0 4 (.reg 1) 557 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_553 : lean_farms.insns.getD 553 .bad = .alu true 0xb0 6 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_554 : lean_farms.insns.getD 554 .bad = .alu true 0x0 6 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_555 : lean_farms.insns.getD 555 .bad = .alu true 0xb0 5 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_556 : lean_farms.insns.getD 556 .bad = .ja 540 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_557 : lean_farms.insns.getD 557 .bad = .alu true 0x10 1 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_558 : lean_farms.insns.getD 558 .bad = .alu true 0x40 3 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_559 : lean_farms.insns.getD 559 .bad = .alu true 0x0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_560 : lean_farms.insns.getD 560 .bad = .ja 540 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_561 : lean_farms.insns.getD 561 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_562 : lean_farms.insns.getD 562 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_563 : lean_farms.insns.getD 563 .bad = .alu true 0xb0 6 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_564 : lean_farms.insns.getD 564 .bad = .alu true 0xb0 7 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_565 : lean_farms.insns.getD 565 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_566 : lean_farms.insns.getD 566 .bad = .alu true 0xb0 3 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_567 : lean_farms.insns.getD 567 .bad = .alu true 0x50 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_568 : lean_farms.insns.getD 568 .bad = .alu true 0x70 1 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_569 : lean_farms.insns.getD 569 .bad = .alu true 0xb0 4 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_570 : lean_farms.insns.getD 570 .bad = .alu true 0x50 4 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_571 : lean_farms.insns.getD 571 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_572 : lean_farms.insns.getD 572 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_573 : lean_farms.insns.getD 573 .bad = .alu true 0x20 8 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_574 : lean_farms.insns.getD 574 .bad = .alu true 0x20 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_575 : lean_farms.insns.getD 575 .bad = .alu true 0x20 4 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_576 : lean_farms.insns.getD 576 .bad = .alu true 0x20 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_577 : lean_farms.insns.getD 577 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_578 : lean_farms.insns.getD 578 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_579 : lean_farms.insns.getD 579 .bad = .alu true 0xb0 9 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_580 : lean_farms.insns.getD 580 .bad = .alu true 0x50 9 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_581 : lean_farms.insns.getD 581 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_582 : lean_farms.insns.getD 582 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_583 : lean_farms.insns.getD 583 .bad = .alu true 0x50 9 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_584 : lean_farms.insns.getD 584 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_585 : lean_farms.insns.getD 585 .bad = .alu true 0x50 8 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_586 : lean_farms.insns.getD 586 .bad = .alu true 0xb0 9 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_587 : lean_farms.insns.getD 587 .bad = .alu true 0x60 9 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_588 : lean_farms.insns.getD 588 .bad = .alu true 0x40 8 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_589 : lean_farms.insns.getD 589 .bad = .alu true 0x70 3 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_590 : lean_farms.insns.getD 590 .bad = .alu true 0x0 1 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_591 : lean_farms.insns.getD 591 .bad = .alu true 0x70 4 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_592 : lean_farms.insns.getD 592 .bad = .alu true 0x0 1 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_593 : lean_farms.insns.getD 593 .bad = .alu true 0x70 2 (.imm 0x20) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_594 : lean_farms.insns.getD 594 .bad = .alu true 0x0 1 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_595 : lean_farms.insns.getD 595 .bad = .jmp true 0x10 1 (.imm 0x0) 609 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_596 : lean_farms.insns.getD 596 .bad = .jmp true 0xa0 1 (.reg 6) 600 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_597 : lean_farms.insns.getD 597 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_598 : lean_farms.insns.getD 598 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_599 : lean_farms.insns.getD 599 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_600 : lean_farms.insns.getD 600 .bad = .alu true 0xb0 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_601 : lean_farms.insns.getD 601 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_602 : lean_farms.insns.getD 602 .bad = .alu true 0xb0 4 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_603 : lean_farms.insns.getD 603 .bad = .alu true 0xb0 5 (.imm 0x40) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_604 : lean_farms.insns.getD 604 .bad = .call 540 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_605 : lean_farms.insns.getD 605 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_606 : lean_farms.insns.getD 606 .bad = .store 8 7 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_607 : lean_farms.insns.getD 607 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_608 : lean_farms.insns.getD 608 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_609 : lean_farms.insns.getD 609 .bad = .jmp true 0x10 6 (.imm 0x0) 612 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_610 : lean_farms.insns.getD 610 .bad = .alu true 0x30 8 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_611 : lean_farms.insns.getD 611 .bad = .ja 613 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_612 : lean_farms.insns.getD 612 .bad = .alu true 0xb0 8 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_613 : lean_farms.insns.getD 613 .bad = .store 8 7 (.reg 8) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_614 : lean_farms.insns.getD 614 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_615 : lean_farms.insns.getD 615 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_616 : lean_farms.insns.getD 616 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_617 : lean_farms.insns.getD 617 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_618 : lean_farms.insns.getD 618 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_619 : lean_farms.insns.getD 619 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_620 : lean_farms.insns.getD 620 .bad = .jmp true 0x10 8 (.imm 0x0) 653 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_621 : lean_farms.insns.getD 621 .bad = .jmp true 0x10 6 (.imm 0x0) 650 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_622 : lean_farms.insns.getD 622 .bad = .jmp true 0x10 7 (.imm 0x0) 647 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_623 : lean_farms.insns.getD 623 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_624 : lean_farms.insns.getD 624 .bad = .alu true 0x40 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_625 : lean_farms.insns.getD 625 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_626 : lean_farms.insns.getD 626 .bad = .jmp true 0xb0 1 (.reg 5) 639 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_627 : lean_farms.insns.getD 627 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_628 : lean_farms.insns.getD 628 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_629 : lean_farms.insns.getD 629 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_630 : lean_farms.insns.getD 630 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_631 : lean_farms.insns.getD 631 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_632 : lean_farms.insns.getD 632 .bad = .call 563 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_633 : lean_farms.insns.getD 633 .bad = .jmp true 0x50 0 (.imm 0x0) 638 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_634 : lean_farms.insns.getD 634 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_635 : lean_farms.insns.getD 635 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_636 : lean_farms.insns.getD 636 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_637 : lean_farms.insns.getD 637 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_638 : lean_farms.insns.getD 638 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_639 : lean_farms.insns.getD 639 .bad = .alu true 0x20 6 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_640 : lean_farms.insns.getD 640 .bad = .jmp true 0x10 8 (.imm 0x0) 643 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_641 : lean_farms.insns.getD 641 .bad = .alu true 0x30 6 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_642 : lean_farms.insns.getD 642 .bad = .ja 644 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_643 : lean_farms.insns.getD 643 .bad = .alu true 0xb0 6 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_644 : lean_farms.insns.getD 644 .bad = .store 8 9 (.reg 6) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_645 : lean_farms.insns.getD 645 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_646 : lean_farms.insns.getD 646 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_647 : lean_farms.insns.getD 647 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_648 : lean_farms.insns.getD 648 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_649 : lean_farms.insns.getD 649 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_650 : lean_farms.insns.getD 650 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_651 : lean_farms.insns.getD 651 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_652 : lean_farms.insns.getD 652 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_653 : lean_farms.insns.getD 653 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_654 : lean_farms.insns.getD 654 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_655 : lean_farms.insns.getD 655 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_656 : lean_farms.insns.getD 656 .bad = .alu true 0xb0 6 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_657 : lean_farms.insns.getD 657 .bad = .alu true 0xb0 7 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_658 : lean_farms.insns.getD 658 .bad = .load 8 3 7 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_659 : lean_farms.insns.getD 659 .bad = .jmp true 0x20 2 (.reg 4) 674 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_660 : lean_farms.insns.getD 660 .bad = .alu true 0xb0 0 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_661 : lean_farms.insns.getD 661 .bad = .alu true 0x10 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_662 : lean_farms.insns.getD 662 .bad = .alu true 0xb0 2 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_663 : lean_farms.insns.getD 663 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_664 : lean_farms.insns.getD 664 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_665 : lean_farms.insns.getD 665 .bad = .call 616 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_666 : lean_farms.insns.getD 666 .bad = .jmp true 0x50 0 (.imm 0x0) 673 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_667 : lean_farms.insns.getD 667 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_668 : lean_farms.insns.getD 668 .bad = .alu true 0x0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_669 : lean_farms.insns.getD 669 .bad = .jmp true 0x20 6 (.reg 1) 674 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_670 : lean_farms.insns.getD 670 .bad = .store 8 7 (.reg 1) 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_671 : lean_farms.insns.getD 671 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_672 : lean_farms.insns.getD 672 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_673 : lean_farms.insns.getD 673 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_674 : lean_farms.insns.getD 674 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_675 : lean_farms.insns.getD 675 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_676 : lean_farms.insns.getD 676 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_677 : lean_farms.insns.getD 677 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_678 : lean_farms.insns.getD 678 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_679 : lean_farms.insns.getD 679 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_680 : lean_farms.insns.getD 680 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_681 : lean_farms.insns.getD 681 .bad = .jmp true 0x10 8 (.imm 0x0) 733 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_682 : lean_farms.insns.getD 682 .bad = .jmp true 0x10 6 (.imm 0x0) 730 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_683 : lean_farms.insns.getD 683 .bad = .jmp true 0x10 7 (.imm 0x0) 727 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_684 : lean_farms.insns.getD 684 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_685 : lean_farms.insns.getD 685 .bad = .alu true 0x0 4 (.imm 0xfffffffffffffff8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_686 : lean_farms.insns.getD 686 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_687 : lean_farms.insns.getD 687 .bad = .alu true 0xb0 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_688 : lean_farms.insns.getD 688 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_689 : lean_farms.insns.getD 689 .bad = .call 616 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_690 : lean_farms.insns.getD 690 .bad = .jmp true 0x50 0 (.imm 0x0) 726 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_691 : lean_farms.insns.getD 691 .bad = .load 8 1 10 0xfffffffffffffff8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_692 : lean_farms.insns.getD 692 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_693 : lean_farms.insns.getD 693 .bad = .alu true 0x40 2 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_694 : lean_farms.insns.getD 694 .bad = .alu false 0xb0 5 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_695 : lean_farms.insns.getD 695 .bad = .jmp true 0xb0 2 (.reg 5) 710 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_696 : lean_farms.insns.getD 696 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_697 : lean_farms.insns.getD 697 .bad = .alu true 0x20 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_698 : lean_farms.insns.getD 698 .bad = .alu true 0xb0 3 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_699 : lean_farms.insns.getD 699 .bad = .alu true 0x20 3 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_700 : lean_farms.insns.getD 700 .bad = .jmp true 0x10 2 (.reg 3) 707 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_701 : lean_farms.insns.getD 701 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_702 : lean_farms.insns.getD 702 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_703 : lean_farms.insns.getD 703 .bad = .jmp true 0x20 1 (.reg 2) 733 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_704 : lean_farms.insns.getD 704 .bad = .store 8 9 (.reg 2) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_705 : lean_farms.insns.getD 705 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_706 : lean_farms.insns.getD 706 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_707 : lean_farms.insns.getD 707 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_708 : lean_farms.insns.getD 708 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_709 : lean_farms.insns.getD 709 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_710 : lean_farms.insns.getD 710 .bad = .alu true 0x20 6 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_711 : lean_farms.insns.getD 711 .bad = .jmp true 0x10 8 (.imm 0x0) 716 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_712 : lean_farms.insns.getD 712 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_713 : lean_farms.insns.getD 713 .bad = .alu true 0x90 2 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_714 : lean_farms.insns.getD 714 .bad = .jmp true 0x50 2 (.imm 0x0) 717 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_715 : lean_farms.insns.getD 715 .bad = .ja 723 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_716 : lean_farms.insns.getD 716 .bad = .jmp true 0x10 6 (.imm 0x0) 723 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_717 : lean_farms.insns.getD 717 .bad = .alu true 0xb0 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_718 : lean_farms.insns.getD 718 .bad = .alu true 0x0 2 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_719 : lean_farms.insns.getD 719 .bad = .jmp true 0x20 1 (.reg 2) 733 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_720 : lean_farms.insns.getD 720 .bad = .store 8 9 (.reg 2) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_721 : lean_farms.insns.getD 721 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_722 : lean_farms.insns.getD 722 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_723 : lean_farms.insns.getD 723 .bad = .store 8 9 (.reg 1) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_724 : lean_farms.insns.getD 724 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_725 : lean_farms.insns.getD 725 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_726 : lean_farms.insns.getD 726 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_727 : lean_farms.insns.getD 727 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_728 : lean_farms.insns.getD 728 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_729 : lean_farms.insns.getD 729 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_730 : lean_farms.insns.getD 730 .bad = .store 8 9 (.imm 0x0) 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_731 : lean_farms.insns.getD 731 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_732 : lean_farms.insns.getD 732 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_733 : lean_farms.insns.getD 733 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_734 : lean_farms.insns.getD 734 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_735 : lean_farms.insns.getD 735 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_736 : lean_farms.insns.getD 736 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_737 : lean_farms.insns.getD 737 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_738 : lean_farms.insns.getD 738 .bad = .store 8 10 (.reg 3) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_739 : lean_farms.insns.getD 739 .bad = .store 8 10 (.reg 4) 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_740 : lean_farms.insns.getD 740 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_741 : lean_farms.insns.getD 741 .bad = .load 8 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_742 : lean_farms.insns.getD 742 .bad = .store 8 10 (.reg 0) 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_743 : lean_farms.insns.getD 743 .bad = .load 8 0 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_744 : lean_farms.insns.getD 744 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_745 : lean_farms.insns.getD 745 .bad = .load 8 0 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_746 : lean_farms.insns.getD 746 .bad = .store 8 10 (.reg 0) 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_747 : lean_farms.insns.getD 747 .bad = .load 8 0 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_748 : lean_farms.insns.getD 748 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_749 : lean_farms.insns.getD 749 .bad = .load 8 0 1 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_750 : lean_farms.insns.getD 750 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_751 : lean_farms.insns.getD 751 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_752 : lean_farms.insns.getD 752 .bad = .load 8 2 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_753 : lean_farms.insns.getD 753 .bad = .call 235 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_754 : lean_farms.insns.getD 754 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_755 : lean_farms.insns.getD 755 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_756 : lean_farms.insns.getD 756 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_757 : lean_farms.insns.getD 757 .bad = .alu true 0x0 2 (.imm 0x88) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_758 : lean_farms.insns.getD 758 .bad = .load 8 1 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_759 : lean_farms.insns.getD 759 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_760 : lean_farms.insns.getD 760 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_761 : lean_farms.insns.getD 761 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_762 : lean_farms.insns.getD 762 .bad = .jmp true 0x10 1 (.imm 0x0) 1069 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_763 : lean_farms.insns.getD 763 .bad = .load 8 1 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_764 : lean_farms.insns.getD 764 .bad = .load 8 1 1 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_765 : lean_farms.insns.getD 765 .bad = .jmp true 0x50 1 (.imm 0xa5) 1066 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_766 : lean_farms.insns.getD 766 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_767 : lean_farms.insns.getD 767 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_768 : lean_farms.insns.getD 768 .bad = .load 8 3 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_769 : lean_farms.insns.getD 769 .bad = .load 8 4 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_770 : lean_farms.insns.getD 770 .bad = .call 265 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_771 : lean_farms.insns.getD 771 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_772 : lean_farms.insns.getD 772 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_773 : lean_farms.insns.getD 773 .bad = .load 8 0 7 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_774 : lean_farms.insns.getD 774 .bad = .store 8 10 (.reg 0) 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_775 : lean_farms.insns.getD 775 .bad = .load 8 0 7 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_776 : lean_farms.insns.getD 776 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_777 : lean_farms.insns.getD 777 .bad = .load 8 0 7 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_778 : lean_farms.insns.getD 778 .bad = .store 8 10 (.reg 0) 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_779 : lean_farms.insns.getD 779 .bad = .load 1 0 6 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_780 : lean_farms.insns.getD 780 .bad = .store 8 10 (.reg 0) 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_781 : lean_farms.insns.getD 781 .bad = .load 8 0 6 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_782 : lean_farms.insns.getD 782 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_783 : lean_farms.insns.getD 783 .bad = .load 8 0 6 0xb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_784 : lean_farms.insns.getD 784 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_785 : lean_farms.insns.getD 785 .bad = .load 8 0 6 0xc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_786 : lean_farms.insns.getD 786 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_787 : lean_farms.insns.getD 787 .bad = .load 8 0 6 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_788 : lean_farms.insns.getD 788 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_789 : lean_farms.insns.getD 789 .bad = .load 8 8 6 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_790 : lean_farms.insns.getD 790 .bad = .load 8 0 6 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_791 : lean_farms.insns.getD 791 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_792 : lean_farms.insns.getD 792 .bad = .load 8 0 6 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_793 : lean_farms.insns.getD 793 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_794 : lean_farms.insns.getD 794 .bad = .load 8 9 6 0xe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_795 : lean_farms.insns.getD 795 .bad = .load 8 0 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_796 : lean_farms.insns.getD 796 .bad = .load 1 0 0 0x84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_797 : lean_farms.insns.getD 797 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_798 : lean_farms.insns.getD 798 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_799 : lean_farms.insns.getD 799 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_800 : lean_farms.insns.getD 800 .bad = .syscall 0xd56b5fe9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_801 : lean_farms.insns.getD 801 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_802 : lean_farms.insns.getD 802 .bad = .load 8 1 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_803 : lean_farms.insns.getD 803 .bad = .load 8 5 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_804 : lean_farms.insns.getD 804 .bad = .jmp true 0x30 1 (.reg 5) 806 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_805 : lean_farms.insns.getD 805 .bad = .store 8 10 (.reg 1) 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_806 : lean_farms.insns.getD 806 .bad = .load 8 0 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_807 : lean_farms.insns.getD 807 .bad = .load 8 5 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_808 : lean_farms.insns.getD 808 .bad = .jmp true 0xb0 0 (.reg 5) 997 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_809 : lean_farms.insns.getD 809 .bad = .load 8 0 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_810 : lean_farms.insns.getD 810 .bad = .jmp true 0x10 0 (.imm 0x0) 930 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_811 : lean_farms.insns.getD 811 .bad = .load 8 0 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_812 : lean_farms.insns.getD 812 .bad = .jmp true 0x10 0 (.imm 0x0) 825 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_813 : lean_farms.insns.getD 813 .bad = .load 8 1 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_814 : lean_farms.insns.getD 814 .bad = .alu true 0x10 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_815 : lean_farms.insns.getD 815 .bad = .load 8 2 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_816 : lean_farms.insns.getD 816 .bad = .alu true 0x20 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_817 : lean_farms.insns.getD 817 .bad = .jmp true 0x10 0 (.imm 0x0) 822 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_818 : lean_farms.insns.getD 818 .bad = .load 8 5 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_819 : lean_farms.insns.getD 819 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_820 : lean_farms.insns.getD 820 .bad = .alu true 0x30 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_821 : lean_farms.insns.getD 821 .bad = .ja 823 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_822 : lean_farms.insns.getD 822 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_823 : lean_farms.insns.getD 823 .bad = .jmp true 0x50 3 (.reg 1) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_824 : lean_farms.insns.getD 824 .bad = .ja 826 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_825 : lean_farms.insns.getD 825 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_826 : lean_farms.insns.getD 826 .bad = .load 8 0 10 0xfffffffffffffe78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_827 : lean_farms.insns.getD 827 .bad = .alu true 0x0 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_828 : lean_farms.insns.getD 828 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_829 : lean_farms.insns.getD 829 .bad = .load 8 0 10 0xfffffffffffffe78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_830 : lean_farms.insns.getD 830 .bad = .load 8 5 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_831 : lean_farms.insns.getD 831 .bad = .jmp true 0x20 0 (.reg 5) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_832 : lean_farms.insns.getD 832 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_833 : lean_farms.insns.getD 833 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff58) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_834 : lean_farms.insns.getD 834 .bad = .load 8 1 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_835 : lean_farms.insns.getD 835 .bad = .load 8 2 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_836 : lean_farms.insns.getD 836 .bad = .load 8 3 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_837 : lean_farms.insns.getD 837 .bad = .call 616 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_838 : lean_farms.insns.getD 838 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_839 : lean_farms.insns.getD 839 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_840 : lean_farms.insns.getD 840 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_841 : lean_farms.insns.getD 841 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_842 : lean_farms.insns.getD 842 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_843 : lean_farms.insns.getD 843 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff58) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_844 : lean_farms.insns.getD 844 .bad = .load 8 1 10 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_845 : lean_farms.insns.getD 845 .bad = .load 8 2 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_846 : lean_farms.insns.getD 846 .bad = .load 8 3 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_847 : lean_farms.insns.getD 847 .bad = .call 677 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_848 : lean_farms.insns.getD 848 .bad = .jmp true 0x50 0 (.imm 0x0) 1072 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_849 : lean_farms.insns.getD 849 .bad = .load 8 1 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_850 : lean_farms.insns.getD 850 .bad = .load 8 5 10 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_851 : lean_farms.insns.getD 851 .bad = .alu true 0xb0 0 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_852 : lean_farms.insns.getD 852 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_853 : lean_farms.insns.getD 853 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_854 : lean_farms.insns.getD 854 .bad = .alu true 0xb0 5 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_855 : lean_farms.insns.getD 855 .bad = .jmp true 0x20 8 (.reg 5) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_856 : lean_farms.insns.getD 856 .bad = .load 8 5 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_857 : lean_farms.insns.getD 857 .bad = .jmp true 0x20 1 (.reg 5) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_858 : lean_farms.insns.getD 858 .bad = .load 8 0 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_859 : lean_farms.insns.getD 859 .bad = .alu true 0x10 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_860 : lean_farms.insns.getD 860 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_861 : lean_farms.insns.getD 861 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_862 : lean_farms.insns.getD 862 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff48) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_863 : lean_farms.insns.getD 863 .bad = .load 8 0 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_864 : lean_farms.insns.getD 864 .bad = .store 8 10 (.reg 0) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_865 : lean_farms.insns.getD 865 .bad = .load 8 2 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_866 : lean_farms.insns.getD 866 .bad = .load 8 3 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_867 : lean_farms.insns.getD 867 .bad = .load 8 4 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_868 : lean_farms.insns.getD 868 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_869 : lean_farms.insns.getD 869 .bad = .load 8 1 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_870 : lean_farms.insns.getD 870 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_871 : lean_farms.insns.getD 871 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_872 : lean_farms.insns.getD 872 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_873 : lean_farms.insns.getD 873 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_874 : lean_farms.insns.getD 874 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_875 : lean_farms.insns.getD 875 .bad = .alu true 0xb0 5 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_876 : lean_farms.insns.getD 876 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_877 : lean_farms.insns.getD 877 .bad = .alu true 0x0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_878 : lean_farms.insns.getD 878 .bad = .jmp true 0x20 9 (.reg 1) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_879 : lean_farms.insns.getD 879 .bad = .load 8 5 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_880 : lean_farms.insns.getD 880 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_881 : lean_farms.insns.getD 881 .bad = .load 8 5 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_882 : lean_farms.insns.getD 882 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_883 : lean_farms.insns.getD 883 .bad = .load 8 5 10 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_884 : lean_farms.insns.getD 884 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_885 : lean_farms.insns.getD 885 .bad = .store 8 6 (.reg 1) 0xe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_886 : lean_farms.insns.getD 886 .bad = .load 8 5 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_887 : lean_farms.insns.getD 887 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_888 : lean_farms.insns.getD 888 .bad = .store 8 7 (.imm 0x0) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_889 : lean_farms.insns.getD 889 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_890 : lean_farms.insns.getD 890 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_891 : lean_farms.insns.getD 891 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_892 : lean_farms.insns.getD 892 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_893 : lean_farms.insns.getD 893 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_894 : lean_farms.insns.getD 894 .bad = .alu true 0x0 2 (.imm 0xfffffffffffffee0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_895 : lean_farms.insns.getD 895 .bad = .load 8 0 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_896 : lean_farms.insns.getD 896 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_897 : lean_farms.insns.getD 897 .bad = .load 8 0 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_898 : lean_farms.insns.getD 898 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_899 : lean_farms.insns.getD 899 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_900 : lean_farms.insns.getD 900 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_901 : lean_farms.insns.getD 901 .bad = .load 8 0 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_902 : lean_farms.insns.getD 902 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_903 : lean_farms.insns.getD 903 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_904 : lean_farms.insns.getD 904 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff00) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_905 : lean_farms.insns.getD 905 .bad = .store 4 10 (.imm 0x6d726166) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_906 : lean_farms.insns.getD 906 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_907 : lean_farms.insns.getD 907 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff04) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_908 : lean_farms.insns.getD 908 .bad = .load 8 0 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_909 : lean_farms.insns.getD 909 .bad = .store 1 10 (.reg 0) 0xffffffffffffff04 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_910 : lean_farms.insns.getD 910 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_911 : lean_farms.insns.getD 911 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff08) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_912 : lean_farms.insns.getD 912 .bad = .store 8 10 (.reg 1) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_913 : lean_farms.insns.getD 913 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_914 : lean_farms.insns.getD 914 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_915 : lean_farms.insns.getD 915 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_916 : lean_farms.insns.getD 916 .bad = .store 8 10 (.reg 1) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_917 : lean_farms.insns.getD 917 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_918 : lean_farms.insns.getD 918 .bad = .store 8 10 (.reg 3) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_919 : lean_farms.insns.getD 919 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_920 : lean_farms.insns.getD 920 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_921 : lean_farms.insns.getD 921 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff38) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_922 : lean_farms.insns.getD 922 .bad = .store 8 10 (.reg 4) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_923 : lean_farms.insns.getD 923 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_924 : lean_farms.insns.getD 924 .bad = .load 8 3 10 0xfffffffffffffe90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_925 : lean_farms.insns.getD 925 .bad = .load 8 4 10 0xfffffffffffffe60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_926 : lean_farms.insns.getD 926 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_927 : lean_farms.insns.getD 927 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_928 : lean_farms.insns.getD 928 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_929 : lean_farms.insns.getD 929 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_930 : lean_farms.insns.getD 930 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_931 : lean_farms.insns.getD 931 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_932 : lean_farms.insns.getD 932 .bad = .load 8 0 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_933 : lean_farms.insns.getD 933 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_934 : lean_farms.insns.getD 934 .bad = .load 8 2 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_935 : lean_farms.insns.getD 935 .bad = .load 8 3 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_936 : lean_farms.insns.getD 936 .bad = .alu true 0xb0 4 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_937 : lean_farms.insns.getD 937 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_938 : lean_farms.insns.getD 938 .bad = .load 8 1 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_939 : lean_farms.insns.getD 939 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_940 : lean_farms.insns.getD 940 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_941 : lean_farms.insns.getD 941 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_942 : lean_farms.insns.getD 942 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_943 : lean_farms.insns.getD 943 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_944 : lean_farms.insns.getD 944 .bad = .alu true 0xb0 5 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_945 : lean_farms.insns.getD 945 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_946 : lean_farms.insns.getD 946 .bad = .alu true 0x0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_947 : lean_farms.insns.getD 947 .bad = .jmp true 0x20 9 (.reg 1) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_948 : lean_farms.insns.getD 948 .bad = .load 8 5 10 0xfffffffffffffe98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_949 : lean_farms.insns.getD 949 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_950 : lean_farms.insns.getD 950 .bad = .store 8 6 (.reg 8) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_951 : lean_farms.insns.getD 951 .bad = .load 8 5 10 0xfffffffffffffe78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_952 : lean_farms.insns.getD 952 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_953 : lean_farms.insns.getD 953 .bad = .store 8 6 (.reg 1) 0xe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_954 : lean_farms.insns.getD 954 .bad = .store 8 7 (.reg 8) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_955 : lean_farms.insns.getD 955 .bad = .store 8 7 (.imm 0x0) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_956 : lean_farms.insns.getD 956 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_957 : lean_farms.insns.getD 957 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_958 : lean_farms.insns.getD 958 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_959 : lean_farms.insns.getD 959 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_960 : lean_farms.insns.getD 960 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_961 : lean_farms.insns.getD 961 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff60) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_962 : lean_farms.insns.getD 962 .bad = .load 8 0 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_963 : lean_farms.insns.getD 963 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_964 : lean_farms.insns.getD 964 .bad = .load 8 0 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_965 : lean_farms.insns.getD 965 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_966 : lean_farms.insns.getD 966 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_967 : lean_farms.insns.getD 967 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_968 : lean_farms.insns.getD 968 .bad = .load 8 0 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_969 : lean_farms.insns.getD 969 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_970 : lean_farms.insns.getD 970 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_971 : lean_farms.insns.getD 971 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_972 : lean_farms.insns.getD 972 .bad = .store 4 10 (.imm 0x6d726166) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_973 : lean_farms.insns.getD 973 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_974 : lean_farms.insns.getD 974 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff84) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_975 : lean_farms.insns.getD 975 .bad = .load 8 0 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_976 : lean_farms.insns.getD 976 .bad = .store 1 10 (.reg 0) 0xffffffffffffff84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_977 : lean_farms.insns.getD 977 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_978 : lean_farms.insns.getD 978 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff88) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_979 : lean_farms.insns.getD 979 .bad = .store 8 10 (.reg 1) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_980 : lean_farms.insns.getD 980 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_981 : lean_farms.insns.getD 981 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_982 : lean_farms.insns.getD 982 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_983 : lean_farms.insns.getD 983 .bad = .store 8 10 (.reg 1) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_984 : lean_farms.insns.getD 984 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_985 : lean_farms.insns.getD 985 .bad = .store 8 10 (.reg 3) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_986 : lean_farms.insns.getD 986 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_987 : lean_farms.insns.getD 987 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_988 : lean_farms.insns.getD 988 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_989 : lean_farms.insns.getD 989 .bad = .store 8 10 (.reg 4) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_990 : lean_farms.insns.getD 990 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_991 : lean_farms.insns.getD 991 .bad = .load 8 3 10 0xfffffffffffffe70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_992 : lean_farms.insns.getD 992 .bad = .load 8 4 10 0xfffffffffffffe60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_993 : lean_farms.insns.getD 993 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_994 : lean_farms.insns.getD 994 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_995 : lean_farms.insns.getD 995 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_996 : lean_farms.insns.getD 996 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_997 : lean_farms.insns.getD 997 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_998 : lean_farms.insns.getD 998 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_999 : lean_farms.insns.getD 999 .bad = .load 8 0 10 0xfffffffffffffe80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1000 : lean_farms.insns.getD 1000 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1001 : lean_farms.insns.getD 1001 .bad = .load 8 2 10 0xfffffffffffffeb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1002 : lean_farms.insns.getD 1002 .bad = .load 8 3 10 0xfffffffffffffeb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1003 : lean_farms.insns.getD 1003 .bad = .alu true 0xb0 4 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1004 : lean_farms.insns.getD 1004 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1005 : lean_farms.insns.getD 1005 .bad = .load 8 1 10 0xfffffffffffffed8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1006 : lean_farms.insns.getD 1006 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1007 : lean_farms.insns.getD 1007 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1008 : lean_farms.insns.getD 1008 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1009 : lean_farms.insns.getD 1009 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1010 : lean_farms.insns.getD 1010 .bad = .store 8 10 (.reg 0) 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1011 : lean_farms.insns.getD 1011 .bad = .alu true 0xb0 5 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1012 : lean_farms.insns.getD 1012 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1013 : lean_farms.insns.getD 1013 .bad = .alu true 0x0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1014 : lean_farms.insns.getD 1014 .bad = .jmp true 0x20 9 (.reg 1) 1063 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1015 : lean_farms.insns.getD 1015 .bad = .load 8 5 10 0xfffffffffffffe88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1016 : lean_farms.insns.getD 1016 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1017 : lean_farms.insns.getD 1017 .bad = .store 8 6 (.reg 8) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1018 : lean_farms.insns.getD 1018 .bad = .load 8 5 10 0xfffffffffffffe78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1019 : lean_farms.insns.getD 1019 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1020 : lean_farms.insns.getD 1020 .bad = .store 8 6 (.reg 1) 0xe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1021 : lean_farms.insns.getD 1021 .bad = .store 8 7 (.reg 8) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1022 : lean_farms.insns.getD 1022 .bad = .store 8 7 (.imm 0x0) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1023 : lean_farms.insns.getD 1023 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1024 : lean_farms.insns.getD 1024 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1025 : lean_farms.insns.getD 1025 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1026 : lean_farms.insns.getD 1026 .bad = .jmp true 0x50 1 (.imm 0x0) 1071 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1027 : lean_farms.insns.getD 1027 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1028 : lean_farms.insns.getD 1028 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff60) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1029 : lean_farms.insns.getD 1029 .bad = .load 8 0 10 0xfffffffffffffea0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1030 : lean_farms.insns.getD 1030 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1031 : lean_farms.insns.getD 1031 .bad = .load 8 0 10 0xfffffffffffffec0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1032 : lean_farms.insns.getD 1032 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1033 : lean_farms.insns.getD 1033 .bad = .load 8 0 10 0xfffffffffffffed0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1034 : lean_farms.insns.getD 1034 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1035 : lean_farms.insns.getD 1035 .bad = .load 8 0 10 0xfffffffffffffec8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1036 : lean_farms.insns.getD 1036 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1037 : lean_farms.insns.getD 1037 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1038 : lean_farms.insns.getD 1038 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff80) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1039 : lean_farms.insns.getD 1039 .bad = .store 4 10 (.imm 0x6d726166) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1040 : lean_farms.insns.getD 1040 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1041 : lean_farms.insns.getD 1041 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff84) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1042 : lean_farms.insns.getD 1042 .bad = .load 8 0 10 0xfffffffffffffea8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1043 : lean_farms.insns.getD 1043 .bad = .store 1 10 (.reg 0) 0xffffffffffffff84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1044 : lean_farms.insns.getD 1044 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1045 : lean_farms.insns.getD 1045 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff88) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1046 : lean_farms.insns.getD 1046 .bad = .store 8 10 (.reg 1) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1047 : lean_farms.insns.getD 1047 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1048 : lean_farms.insns.getD 1048 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1049 : lean_farms.insns.getD 1049 .bad = .store 8 10 (.reg 6) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1050 : lean_farms.insns.getD 1050 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1051 : lean_farms.insns.getD 1051 .bad = .store 8 10 (.reg 3) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1052 : lean_farms.insns.getD 1052 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1053 : lean_farms.insns.getD 1053 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1054 : lean_farms.insns.getD 1054 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1055 : lean_farms.insns.getD 1055 .bad = .store 8 10 (.reg 4) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1056 : lean_farms.insns.getD 1056 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1057 : lean_farms.insns.getD 1057 .bad = .load 8 3 10 0xfffffffffffffe58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1058 : lean_farms.insns.getD 1058 .bad = .load 8 4 10 0xfffffffffffffe60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1059 : lean_farms.insns.getD 1059 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1060 : lean_farms.insns.getD 1060 .bad = .load 8 1 10 0xfffffffffffffe68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1061 : lean_farms.insns.getD 1061 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1062 : lean_farms.insns.getD 1062 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1063 : lean_farms.insns.getD 1063 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1064 : lean_farms.insns.getD 1064 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1065 : lean_farms.insns.getD 1065 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1066 : lean_farms.insns.getD 1066 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1067 : lean_farms.insns.getD 1067 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1068 : lean_farms.insns.getD 1068 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1069 : lean_farms.insns.getD 1069 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1070 : lean_farms.insns.getD 1070 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1071 : lean_farms.insns.getD 1071 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1072 : lean_farms.insns.getD 1072 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1073 : lean_farms.insns.getD 1073 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1074 : lean_farms.insns.getD 1074 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1075 : lean_farms.insns.getD 1075 .bad = .alu true 0xb0 8 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1076 : lean_farms.insns.getD 1076 .bad = .store 8 10 (.reg 4) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1077 : lean_farms.insns.getD 1077 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1078 : lean_farms.insns.getD 1078 .bad = .load 8 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1079 : lean_farms.insns.getD 1079 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1080 : lean_farms.insns.getD 1080 .bad = .load 8 0 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1081 : lean_farms.insns.getD 1081 .bad = .store 8 10 (.reg 0) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1082 : lean_farms.insns.getD 1082 .bad = .load 8 0 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1083 : lean_farms.insns.getD 1083 .bad = .store 8 10 (.reg 0) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1084 : lean_farms.insns.getD 1084 .bad = .load 8 0 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1085 : lean_farms.insns.getD 1085 .bad = .store 8 10 (.reg 0) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1086 : lean_farms.insns.getD 1086 .bad = .load 8 9 1 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1087 : lean_farms.insns.getD 1087 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1088 : lean_farms.insns.getD 1088 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1089 : lean_farms.insns.getD 1089 .bad = .call 235 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1090 : lean_farms.insns.getD 1090 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1091 : lean_farms.insns.getD 1091 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1092 : lean_farms.insns.getD 1092 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1093 : lean_farms.insns.getD 1093 .bad = .alu true 0x0 2 (.imm 0x68) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1094 : lean_farms.insns.getD 1094 .bad = .load 8 1 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1095 : lean_farms.insns.getD 1095 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1096 : lean_farms.insns.getD 1096 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1097 : lean_farms.insns.getD 1097 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1098 : lean_farms.insns.getD 1098 .bad = .jmp true 0x10 1 (.imm 0x0) 1745 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1099 : lean_farms.insns.getD 1099 .bad = .load 8 1 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1100 : lean_farms.insns.getD 1100 .bad = .load 8 1 1 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1101 : lean_farms.insns.getD 1101 .bad = .jmp true 0x50 1 (.imm 0xa5) 1742 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1102 : lean_farms.insns.getD 1102 .bad = .load 1 1 7 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1103 : lean_farms.insns.getD 1103 .bad = .jmp true 0x50 1 (.imm 0x0) 1107 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1104 : lean_farms.insns.getD 1104 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1105 : lean_farms.insns.getD 1105 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1106 : lean_farms.insns.getD 1106 .bad = .ja 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1107 : lean_farms.insns.getD 1107 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1108 : lean_farms.insns.getD 1108 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1109 : lean_farms.insns.getD 1109 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1110 : lean_farms.insns.getD 1110 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1111 : lean_farms.insns.getD 1111 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1112 : lean_farms.insns.getD 1112 .bad = .jmp true 0x10 1 (.imm 0x0) 1739 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1113 : lean_farms.insns.getD 1113 .bad = .load 8 1 7 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1114 : lean_farms.insns.getD 1114 .bad = .jmp true 0x10 1 (.imm 0x60) 1118 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1115 : lean_farms.insns.getD 1115 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1116 : lean_farms.insns.getD 1116 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1117 : lean_farms.insns.getD 1117 .bad = .ja 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1118 : lean_farms.insns.getD 1118 .bad = .load 8 1 7 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1119 : lean_farms.insns.getD 1119 .bad = .jmp true 0x10 1 (.imm 0x0) 1442 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1120 : lean_farms.insns.getD 1120 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1121 : lean_farms.insns.getD 1121 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1122 : lean_farms.insns.getD 1122 .bad = .alu true 0xb0 3 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1123 : lean_farms.insns.getD 1123 .bad = .load 8 4 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1124 : lean_farms.insns.getD 1124 .bad = .call 265 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1125 : lean_farms.insns.getD 1125 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1126 : lean_farms.insns.getD 1126 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1127 : lean_farms.insns.getD 1127 .bad = .load 8 0 7 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1128 : lean_farms.insns.getD 1128 .bad = .store 8 10 (.reg 0) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1129 : lean_farms.insns.getD 1129 .bad = .load 8 0 7 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1130 : lean_farms.insns.getD 1130 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1131 : lean_farms.insns.getD 1131 .bad = .load 8 0 7 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1132 : lean_farms.insns.getD 1132 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1133 : lean_farms.insns.getD 1133 .bad = .load 8 0 6 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1134 : lean_farms.insns.getD 1134 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1135 : lean_farms.insns.getD 1135 .bad = .load 8 0 6 0xb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1136 : lean_farms.insns.getD 1136 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1137 : lean_farms.insns.getD 1137 .bad = .load 8 0 6 0xc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1138 : lean_farms.insns.getD 1138 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1139 : lean_farms.insns.getD 1139 .bad = .load 8 0 6 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1140 : lean_farms.insns.getD 1140 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1141 : lean_farms.insns.getD 1141 .bad = .load 8 0 6 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1142 : lean_farms.insns.getD 1142 .bad = .store 8 10 (.reg 0) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1143 : lean_farms.insns.getD 1143 .bad = .load 8 0 6 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1144 : lean_farms.insns.getD 1144 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1145 : lean_farms.insns.getD 1145 .bad = .load 8 0 6 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1146 : lean_farms.insns.getD 1146 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1147 : lean_farms.insns.getD 1147 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1148 : lean_farms.insns.getD 1148 .bad = .load 1 0 0 0x84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1149 : lean_farms.insns.getD 1149 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1150 : lean_farms.insns.getD 1150 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1151 : lean_farms.insns.getD 1151 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1152 : lean_farms.insns.getD 1152 .bad = .syscall 0xd56b5fe9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1153 : lean_farms.insns.getD 1153 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1154 : lean_farms.insns.getD 1154 .bad = .load 8 1 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1155 : lean_farms.insns.getD 1155 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1156 : lean_farms.insns.getD 1156 .bad = .jmp true 0x30 1 (.reg 5) 1158 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1157 : lean_farms.insns.getD 1157 .bad = .store 8 10 (.reg 1) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1158 : lean_farms.insns.getD 1158 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1159 : lean_farms.insns.getD 1159 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1160 : lean_farms.insns.getD 1160 .bad = .jmp true 0xb0 0 (.reg 5) 1366 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1161 : lean_farms.insns.getD 1161 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1162 : lean_farms.insns.getD 1162 .bad = .jmp true 0x10 0 (.imm 0x0) 1290 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1163 : lean_farms.insns.getD 1163 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1164 : lean_farms.insns.getD 1164 .bad = .jmp true 0x10 0 (.imm 0x0) 1177 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1165 : lean_farms.insns.getD 1165 .bad = .load 8 1 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1166 : lean_farms.insns.getD 1166 .bad = .alu true 0x10 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1167 : lean_farms.insns.getD 1167 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1168 : lean_farms.insns.getD 1168 .bad = .alu true 0x20 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1169 : lean_farms.insns.getD 1169 .bad = .jmp true 0x10 0 (.imm 0x0) 1174 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1170 : lean_farms.insns.getD 1170 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1171 : lean_farms.insns.getD 1171 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1172 : lean_farms.insns.getD 1172 .bad = .alu true 0x30 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1173 : lean_farms.insns.getD 1173 .bad = .ja 1175 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1174 : lean_farms.insns.getD 1174 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1175 : lean_farms.insns.getD 1175 .bad = .jmp true 0x50 3 (.reg 1) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1176 : lean_farms.insns.getD 1176 .bad = .ja 1178 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1177 : lean_farms.insns.getD 1177 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1178 : lean_farms.insns.getD 1178 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1179 : lean_farms.insns.getD 1179 .bad = .alu true 0x0 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1180 : lean_farms.insns.getD 1180 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1181 : lean_farms.insns.getD 1181 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1182 : lean_farms.insns.getD 1182 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1183 : lean_farms.insns.getD 1183 .bad = .jmp true 0x20 0 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1184 : lean_farms.insns.getD 1184 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1185 : lean_farms.insns.getD 1185 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffa0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1186 : lean_farms.insns.getD 1186 .bad = .load 8 1 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1187 : lean_farms.insns.getD 1187 .bad = .load 8 2 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1188 : lean_farms.insns.getD 1188 .bad = .load 8 3 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1189 : lean_farms.insns.getD 1189 .bad = .call 616 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1190 : lean_farms.insns.getD 1190 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1191 : lean_farms.insns.getD 1191 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1192 : lean_farms.insns.getD 1192 .bad = .load 8 0 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1193 : lean_farms.insns.getD 1193 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1194 : lean_farms.insns.getD 1194 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1195 : lean_farms.insns.getD 1195 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffa0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1196 : lean_farms.insns.getD 1196 .bad = .load 8 1 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1197 : lean_farms.insns.getD 1197 .bad = .load 8 2 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1198 : lean_farms.insns.getD 1198 .bad = .load 8 3 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1199 : lean_farms.insns.getD 1199 .bad = .call 677 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1200 : lean_farms.insns.getD 1200 .bad = .jmp true 0x50 0 (.imm 0x0) 1748 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1201 : lean_farms.insns.getD 1201 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1202 : lean_farms.insns.getD 1202 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1203 : lean_farms.insns.getD 1203 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1204 : lean_farms.insns.getD 1204 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1205 : lean_farms.insns.getD 1205 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1206 : lean_farms.insns.getD 1206 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1207 : lean_farms.insns.getD 1207 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1208 : lean_farms.insns.getD 1208 .bad = .jmp true 0x20 0 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1209 : lean_farms.insns.getD 1209 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1210 : lean_farms.insns.getD 1210 .bad = .jmp true 0x20 1 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1211 : lean_farms.insns.getD 1211 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1212 : lean_farms.insns.getD 1212 .bad = .alu true 0x10 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1213 : lean_farms.insns.getD 1213 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1214 : lean_farms.insns.getD 1214 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1215 : lean_farms.insns.getD 1215 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff90) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1216 : lean_farms.insns.getD 1216 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1217 : lean_farms.insns.getD 1217 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1218 : lean_farms.insns.getD 1218 .bad = .load 8 2 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1219 : lean_farms.insns.getD 1219 .bad = .load 8 3 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1220 : lean_farms.insns.getD 1220 .bad = .load 8 4 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1221 : lean_farms.insns.getD 1221 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1222 : lean_farms.insns.getD 1222 .bad = .load 8 1 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1223 : lean_farms.insns.getD 1223 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1224 : lean_farms.insns.getD 1224 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1225 : lean_farms.insns.getD 1225 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1226 : lean_farms.insns.getD 1226 .bad = .load 8 0 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1227 : lean_farms.insns.getD 1227 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1228 : lean_farms.insns.getD 1228 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1229 : lean_farms.insns.getD 1229 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1230 : lean_farms.insns.getD 1230 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1231 : lean_farms.insns.getD 1231 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1232 : lean_farms.insns.getD 1232 .bad = .load 8 3 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1233 : lean_farms.insns.getD 1233 .bad = .alu true 0x0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1234 : lean_farms.insns.getD 1234 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1235 : lean_farms.insns.getD 1235 .bad = .jmp true 0x20 0 (.reg 3) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1236 : lean_farms.insns.getD 1236 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1237 : lean_farms.insns.getD 1237 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1238 : lean_farms.insns.getD 1238 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1239 : lean_farms.insns.getD 1239 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1240 : lean_farms.insns.getD 1240 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1241 : lean_farms.insns.getD 1241 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1242 : lean_farms.insns.getD 1242 .bad = .store 8 6 (.reg 3) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1243 : lean_farms.insns.getD 1243 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1244 : lean_farms.insns.getD 1244 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1245 : lean_farms.insns.getD 1245 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1246 : lean_farms.insns.getD 1246 .bad = .load 8 3 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1247 : lean_farms.insns.getD 1247 .bad = .load 8 4 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1248 : lean_farms.insns.getD 1248 .bad = .load 8 1 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1249 : lean_farms.insns.getD 1249 .bad = .load 8 0 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1250 : lean_farms.insns.getD 1250 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1251 : lean_farms.insns.getD 1251 .bad = .store 8 7 (.reg 3) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1252 : lean_farms.insns.getD 1252 .bad = .store 8 7 (.reg 4) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1253 : lean_farms.insns.getD 1253 .bad = .store 8 7 (.reg 1) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1254 : lean_farms.insns.getD 1254 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1255 : lean_farms.insns.getD 1255 .bad = .store 8 7 (.reg 5) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1256 : lean_farms.insns.getD 1256 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1257 : lean_farms.insns.getD 1257 .bad = .load 8 3 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1258 : lean_farms.insns.getD 1258 .bad = .load 8 4 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1259 : lean_farms.insns.getD 1259 .bad = .load 8 0 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1260 : lean_farms.insns.getD 1260 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1261 : lean_farms.insns.getD 1261 .bad = .store 8 7 (.reg 1) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1262 : lean_farms.insns.getD 1262 .bad = .store 8 7 (.reg 3) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1263 : lean_farms.insns.getD 1263 .bad = .store 8 7 (.reg 4) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1264 : lean_farms.insns.getD 1264 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1265 : lean_farms.insns.getD 1265 .bad = .store 8 7 (.reg 5) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1266 : lean_farms.insns.getD 1266 .bad = .store 8 7 (.reg 2) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1267 : lean_farms.insns.getD 1267 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1268 : lean_farms.insns.getD 1268 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1269 : lean_farms.insns.getD 1269 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1270 : lean_farms.insns.getD 1270 .bad = .store 8 7 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1271 : lean_farms.insns.getD 1271 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1272 : lean_farms.insns.getD 1272 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1273 : lean_farms.insns.getD 1273 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1274 : lean_farms.insns.getD 1274 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1275 : lean_farms.insns.getD 1275 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1276 : lean_farms.insns.getD 1276 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1277 : lean_farms.insns.getD 1277 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1278 : lean_farms.insns.getD 1278 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1279 : lean_farms.insns.getD 1279 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1280 : lean_farms.insns.getD 1280 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1281 : lean_farms.insns.getD 1281 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1282 : lean_farms.insns.getD 1282 .bad = .store 8 10 (.reg 0) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1283 : lean_farms.insns.getD 1283 .bad = .store 8 10 (.reg 8) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1284 : lean_farms.insns.getD 1284 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1285 : lean_farms.insns.getD 1285 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1286 : lean_farms.insns.getD 1286 .bad = .load 8 4 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1287 : lean_farms.insns.getD 1287 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1288 : lean_farms.insns.getD 1288 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1289 : lean_farms.insns.getD 1289 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1290 : lean_farms.insns.getD 1290 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1291 : lean_farms.insns.getD 1291 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1292 : lean_farms.insns.getD 1292 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1293 : lean_farms.insns.getD 1293 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1294 : lean_farms.insns.getD 1294 .bad = .load 8 2 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1295 : lean_farms.insns.getD 1295 .bad = .load 8 3 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1296 : lean_farms.insns.getD 1296 .bad = .load 8 4 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1297 : lean_farms.insns.getD 1297 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1298 : lean_farms.insns.getD 1298 .bad = .load 8 1 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1299 : lean_farms.insns.getD 1299 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1300 : lean_farms.insns.getD 1300 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1301 : lean_farms.insns.getD 1301 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1302 : lean_farms.insns.getD 1302 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1303 : lean_farms.insns.getD 1303 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1304 : lean_farms.insns.getD 1304 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1305 : lean_farms.insns.getD 1305 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1306 : lean_farms.insns.getD 1306 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1307 : lean_farms.insns.getD 1307 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1308 : lean_farms.insns.getD 1308 .bad = .load 8 3 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1309 : lean_farms.insns.getD 1309 .bad = .alu true 0x0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1310 : lean_farms.insns.getD 1310 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1311 : lean_farms.insns.getD 1311 .bad = .jmp true 0x20 0 (.reg 3) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1312 : lean_farms.insns.getD 1312 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1313 : lean_farms.insns.getD 1313 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1314 : lean_farms.insns.getD 1314 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1315 : lean_farms.insns.getD 1315 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1316 : lean_farms.insns.getD 1316 .bad = .load 8 5 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1317 : lean_farms.insns.getD 1317 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1318 : lean_farms.insns.getD 1318 .bad = .store 8 6 (.reg 3) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1319 : lean_farms.insns.getD 1319 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1320 : lean_farms.insns.getD 1320 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1321 : lean_farms.insns.getD 1321 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1322 : lean_farms.insns.getD 1322 .bad = .load 8 3 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1323 : lean_farms.insns.getD 1323 .bad = .load 8 4 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1324 : lean_farms.insns.getD 1324 .bad = .load 8 1 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1325 : lean_farms.insns.getD 1325 .bad = .load 8 0 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1326 : lean_farms.insns.getD 1326 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1327 : lean_farms.insns.getD 1327 .bad = .store 8 7 (.reg 3) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1328 : lean_farms.insns.getD 1328 .bad = .store 8 7 (.reg 4) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1329 : lean_farms.insns.getD 1329 .bad = .store 8 7 (.reg 1) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1330 : lean_farms.insns.getD 1330 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1331 : lean_farms.insns.getD 1331 .bad = .store 8 7 (.reg 5) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1332 : lean_farms.insns.getD 1332 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1333 : lean_farms.insns.getD 1333 .bad = .load 8 3 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1334 : lean_farms.insns.getD 1334 .bad = .load 8 4 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1335 : lean_farms.insns.getD 1335 .bad = .load 8 0 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1336 : lean_farms.insns.getD 1336 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1337 : lean_farms.insns.getD 1337 .bad = .store 8 7 (.reg 1) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1338 : lean_farms.insns.getD 1338 .bad = .store 8 7 (.reg 3) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1339 : lean_farms.insns.getD 1339 .bad = .store 8 7 (.reg 4) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1340 : lean_farms.insns.getD 1340 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1341 : lean_farms.insns.getD 1341 .bad = .store 8 7 (.reg 5) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1342 : lean_farms.insns.getD 1342 .bad = .store 8 7 (.reg 2) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1343 : lean_farms.insns.getD 1343 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1344 : lean_farms.insns.getD 1344 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1345 : lean_farms.insns.getD 1345 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1346 : lean_farms.insns.getD 1346 .bad = .store 8 7 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1347 : lean_farms.insns.getD 1347 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1348 : lean_farms.insns.getD 1348 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1349 : lean_farms.insns.getD 1349 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1350 : lean_farms.insns.getD 1350 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1351 : lean_farms.insns.getD 1351 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1352 : lean_farms.insns.getD 1352 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1353 : lean_farms.insns.getD 1353 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1354 : lean_farms.insns.getD 1354 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1355 : lean_farms.insns.getD 1355 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1356 : lean_farms.insns.getD 1356 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1357 : lean_farms.insns.getD 1357 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1358 : lean_farms.insns.getD 1358 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1359 : lean_farms.insns.getD 1359 .bad = .store 8 10 (.reg 8) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1360 : lean_farms.insns.getD 1360 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1361 : lean_farms.insns.getD 1361 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1362 : lean_farms.insns.getD 1362 .bad = .load 8 4 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1363 : lean_farms.insns.getD 1363 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1364 : lean_farms.insns.getD 1364 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1365 : lean_farms.insns.getD 1365 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1366 : lean_farms.insns.getD 1366 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1367 : lean_farms.insns.getD 1367 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1368 : lean_farms.insns.getD 1368 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1369 : lean_farms.insns.getD 1369 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1370 : lean_farms.insns.getD 1370 .bad = .load 8 2 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1371 : lean_farms.insns.getD 1371 .bad = .load 8 3 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1372 : lean_farms.insns.getD 1372 .bad = .load 8 4 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1373 : lean_farms.insns.getD 1373 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1374 : lean_farms.insns.getD 1374 .bad = .load 8 1 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1375 : lean_farms.insns.getD 1375 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1376 : lean_farms.insns.getD 1376 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1377 : lean_farms.insns.getD 1377 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1378 : lean_farms.insns.getD 1378 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1379 : lean_farms.insns.getD 1379 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1380 : lean_farms.insns.getD 1380 .bad = .load 8 2 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1381 : lean_farms.insns.getD 1381 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1382 : lean_farms.insns.getD 1382 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1383 : lean_farms.insns.getD 1383 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1384 : lean_farms.insns.getD 1384 .bad = .load 8 3 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1385 : lean_farms.insns.getD 1385 .bad = .alu true 0x0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1386 : lean_farms.insns.getD 1386 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1387 : lean_farms.insns.getD 1387 .bad = .jmp true 0x20 0 (.reg 3) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1388 : lean_farms.insns.getD 1388 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1389 : lean_farms.insns.getD 1389 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1390 : lean_farms.insns.getD 1390 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1391 : lean_farms.insns.getD 1391 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1392 : lean_farms.insns.getD 1392 .bad = .load 8 5 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1393 : lean_farms.insns.getD 1393 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1394 : lean_farms.insns.getD 1394 .bad = .store 8 6 (.reg 3) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1395 : lean_farms.insns.getD 1395 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1396 : lean_farms.insns.getD 1396 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1397 : lean_farms.insns.getD 1397 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1398 : lean_farms.insns.getD 1398 .bad = .load 8 3 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1399 : lean_farms.insns.getD 1399 .bad = .load 8 4 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1400 : lean_farms.insns.getD 1400 .bad = .load 8 1 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1401 : lean_farms.insns.getD 1401 .bad = .load 8 0 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1402 : lean_farms.insns.getD 1402 .bad = .store 8 10 (.reg 0) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1403 : lean_farms.insns.getD 1403 .bad = .store 8 7 (.reg 3) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1404 : lean_farms.insns.getD 1404 .bad = .store 8 7 (.reg 4) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1405 : lean_farms.insns.getD 1405 .bad = .store 8 7 (.reg 1) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1406 : lean_farms.insns.getD 1406 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1407 : lean_farms.insns.getD 1407 .bad = .store 8 7 (.reg 5) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1408 : lean_farms.insns.getD 1408 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1409 : lean_farms.insns.getD 1409 .bad = .load 8 3 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1410 : lean_farms.insns.getD 1410 .bad = .load 8 4 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1411 : lean_farms.insns.getD 1411 .bad = .load 8 0 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1412 : lean_farms.insns.getD 1412 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1413 : lean_farms.insns.getD 1413 .bad = .store 8 7 (.reg 1) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1414 : lean_farms.insns.getD 1414 .bad = .store 8 7 (.reg 3) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1415 : lean_farms.insns.getD 1415 .bad = .store 8 7 (.reg 4) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1416 : lean_farms.insns.getD 1416 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1417 : lean_farms.insns.getD 1417 .bad = .store 8 7 (.reg 5) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1418 : lean_farms.insns.getD 1418 .bad = .store 8 7 (.reg 2) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1419 : lean_farms.insns.getD 1419 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1420 : lean_farms.insns.getD 1420 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1421 : lean_farms.insns.getD 1421 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1422 : lean_farms.insns.getD 1422 .bad = .store 8 7 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1423 : lean_farms.insns.getD 1423 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1424 : lean_farms.insns.getD 1424 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1425 : lean_farms.insns.getD 1425 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1426 : lean_farms.insns.getD 1426 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1427 : lean_farms.insns.getD 1427 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1428 : lean_farms.insns.getD 1428 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1429 : lean_farms.insns.getD 1429 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1430 : lean_farms.insns.getD 1430 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1431 : lean_farms.insns.getD 1431 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1432 : lean_farms.insns.getD 1432 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1433 : lean_farms.insns.getD 1433 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1434 : lean_farms.insns.getD 1434 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1435 : lean_farms.insns.getD 1435 .bad = .store 8 10 (.reg 8) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1436 : lean_farms.insns.getD 1436 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1437 : lean_farms.insns.getD 1437 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1438 : lean_farms.insns.getD 1438 .bad = .load 8 4 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1439 : lean_farms.insns.getD 1439 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1440 : lean_farms.insns.getD 1440 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1441 : lean_farms.insns.getD 1441 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1442 : lean_farms.insns.getD 1442 .bad = .load 1 1 7 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1443 : lean_farms.insns.getD 1443 .bad = .jmp true 0x50 1 (.imm 0x0) 1447 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1444 : lean_farms.insns.getD 1444 .bad = .lddw 1 0x800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1445 : lean_farms.insns.getD 1445 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1446 : lean_farms.insns.getD 1446 .bad = .ja 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1447 : lean_farms.insns.getD 1447 .bad = .load 1 1 8 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1448 : lean_farms.insns.getD 1448 .bad = .jmp true 0x50 1 (.imm 0x0) 1452 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1449 : lean_farms.insns.getD 1449 .bad = .lddw 1 0x800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1450 : lean_farms.insns.getD 1450 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1451 : lean_farms.insns.getD 1451 .bad = .ja 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1452 : lean_farms.insns.getD 1452 .bad = .load 8 0 6 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1453 : lean_farms.insns.getD 1453 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1454 : lean_farms.insns.getD 1454 .bad = .load 8 0 6 0xb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1455 : lean_farms.insns.getD 1455 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1456 : lean_farms.insns.getD 1456 .bad = .load 8 0 6 0xc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1457 : lean_farms.insns.getD 1457 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1458 : lean_farms.insns.getD 1458 .bad = .load 8 0 6 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1459 : lean_farms.insns.getD 1459 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1460 : lean_farms.insns.getD 1460 .bad = .load 8 0 6 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1461 : lean_farms.insns.getD 1461 .bad = .store 8 10 (.reg 0) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1462 : lean_farms.insns.getD 1462 .bad = .load 8 0 6 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1463 : lean_farms.insns.getD 1463 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1464 : lean_farms.insns.getD 1464 .bad = .load 8 0 6 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1465 : lean_farms.insns.getD 1465 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1466 : lean_farms.insns.getD 1466 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1467 : lean_farms.insns.getD 1467 .bad = .load 1 0 0 0x84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1468 : lean_farms.insns.getD 1468 .bad = .store 8 10 (.reg 0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1469 : lean_farms.insns.getD 1469 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1470 : lean_farms.insns.getD 1470 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1471 : lean_farms.insns.getD 1471 .bad = .syscall 0xd56b5fe9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1472 : lean_farms.insns.getD 1472 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1473 : lean_farms.insns.getD 1473 .bad = .load 8 1 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1474 : lean_farms.insns.getD 1474 .bad = .load 8 5 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1475 : lean_farms.insns.getD 1475 .bad = .jmp true 0xa0 1 (.reg 5) 1478 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1476 : lean_farms.insns.getD 1476 .bad = .store 8 10 (.reg 5) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1477 : lean_farms.insns.getD 1477 .bad = .ja 1479 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1478 : lean_farms.insns.getD 1478 .bad = .store 8 10 (.reg 1) 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1479 : lean_farms.insns.getD 1479 .bad = .load 8 0 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1480 : lean_farms.insns.getD 1480 .bad = .load 8 5 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1481 : lean_farms.insns.getD 1481 .bad = .jmp true 0xb0 0 (.reg 5) 1671 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1482 : lean_farms.insns.getD 1482 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1483 : lean_farms.insns.getD 1483 .bad = .jmp true 0x10 0 (.imm 0x0) 1603 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1484 : lean_farms.insns.getD 1484 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1485 : lean_farms.insns.getD 1485 .bad = .jmp true 0x10 0 (.imm 0x0) 1498 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1486 : lean_farms.insns.getD 1486 .bad = .load 8 1 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1487 : lean_farms.insns.getD 1487 .bad = .alu true 0x10 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1488 : lean_farms.insns.getD 1488 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1489 : lean_farms.insns.getD 1489 .bad = .alu true 0x20 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1490 : lean_farms.insns.getD 1490 .bad = .jmp true 0x10 0 (.imm 0x0) 1495 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1491 : lean_farms.insns.getD 1491 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1492 : lean_farms.insns.getD 1492 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1493 : lean_farms.insns.getD 1493 .bad = .alu true 0x30 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1494 : lean_farms.insns.getD 1494 .bad = .ja 1496 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1495 : lean_farms.insns.getD 1495 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1496 : lean_farms.insns.getD 1496 .bad = .jmp true 0x50 3 (.reg 1) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1497 : lean_farms.insns.getD 1497 .bad = .ja 1499 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1498 : lean_farms.insns.getD 1498 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1499 : lean_farms.insns.getD 1499 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1500 : lean_farms.insns.getD 1500 .bad = .alu true 0x0 0 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1501 : lean_farms.insns.getD 1501 .bad = .store 8 10 (.reg 0) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1502 : lean_farms.insns.getD 1502 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1503 : lean_farms.insns.getD 1503 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1504 : lean_farms.insns.getD 1504 .bad = .jmp true 0x20 0 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1505 : lean_farms.insns.getD 1505 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1506 : lean_farms.insns.getD 1506 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffa0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1507 : lean_farms.insns.getD 1507 .bad = .load 8 1 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1508 : lean_farms.insns.getD 1508 .bad = .load 8 2 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1509 : lean_farms.insns.getD 1509 .bad = .load 8 3 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1510 : lean_farms.insns.getD 1510 .bad = .call 616 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1511 : lean_farms.insns.getD 1511 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1512 : lean_farms.insns.getD 1512 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1513 : lean_farms.insns.getD 1513 .bad = .load 8 0 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1514 : lean_farms.insns.getD 1514 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1515 : lean_farms.insns.getD 1515 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1516 : lean_farms.insns.getD 1516 .bad = .alu true 0x0 4 (.imm 0xffffffffffffffa0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1517 : lean_farms.insns.getD 1517 .bad = .load 8 1 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1518 : lean_farms.insns.getD 1518 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1519 : lean_farms.insns.getD 1519 .bad = .load 8 3 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1520 : lean_farms.insns.getD 1520 .bad = .call 677 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1521 : lean_farms.insns.getD 1521 .bad = .jmp true 0x50 0 (.imm 0x0) 1748 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1522 : lean_farms.insns.getD 1522 .bad = .load 8 1 10 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1523 : lean_farms.insns.getD 1523 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1524 : lean_farms.insns.getD 1524 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1525 : lean_farms.insns.getD 1525 .bad = .alu true 0x0 0 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1526 : lean_farms.insns.getD 1526 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1527 : lean_farms.insns.getD 1527 .bad = .load 8 0 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1528 : lean_farms.insns.getD 1528 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1529 : lean_farms.insns.getD 1529 .bad = .jmp true 0x20 0 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1530 : lean_farms.insns.getD 1530 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1531 : lean_farms.insns.getD 1531 .bad = .jmp true 0x20 1 (.reg 5) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1532 : lean_farms.insns.getD 1532 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1533 : lean_farms.insns.getD 1533 .bad = .alu true 0x10 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1534 : lean_farms.insns.getD 1534 .bad = .store 8 10 (.reg 0) 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1535 : lean_farms.insns.getD 1535 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1536 : lean_farms.insns.getD 1536 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff90) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1537 : lean_farms.insns.getD 1537 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1538 : lean_farms.insns.getD 1538 .bad = .store 8 10 (.reg 0) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1539 : lean_farms.insns.getD 1539 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1540 : lean_farms.insns.getD 1540 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1541 : lean_farms.insns.getD 1541 .bad = .load 8 4 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1542 : lean_farms.insns.getD 1542 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1543 : lean_farms.insns.getD 1543 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1544 : lean_farms.insns.getD 1544 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1545 : lean_farms.insns.getD 1545 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1546 : lean_farms.insns.getD 1546 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1547 : lean_farms.insns.getD 1547 .bad = .load 8 0 10 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1548 : lean_farms.insns.getD 1548 .bad = .store 8 10 (.reg 0) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1549 : lean_farms.insns.getD 1549 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1550 : lean_farms.insns.getD 1550 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1551 : lean_farms.insns.getD 1551 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1552 : lean_farms.insns.getD 1552 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1553 : lean_farms.insns.getD 1553 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1554 : lean_farms.insns.getD 1554 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1555 : lean_farms.insns.getD 1555 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1556 : lean_farms.insns.getD 1556 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1557 : lean_farms.insns.getD 1557 .bad = .load 8 5 10 0xfffffffffffffef8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1558 : lean_farms.insns.getD 1558 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1559 : lean_farms.insns.getD 1559 .bad = .store 8 6 (.reg 2) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1560 : lean_farms.insns.getD 1560 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1561 : lean_farms.insns.getD 1561 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1562 : lean_farms.insns.getD 1562 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1563 : lean_farms.insns.getD 1563 .bad = .load 8 2 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1564 : lean_farms.insns.getD 1564 .bad = .load 8 3 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1565 : lean_farms.insns.getD 1565 .bad = .load 8 4 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1566 : lean_farms.insns.getD 1566 .bad = .load 8 1 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1567 : lean_farms.insns.getD 1567 .bad = .store 8 7 (.reg 2) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1568 : lean_farms.insns.getD 1568 .bad = .store 8 7 (.reg 3) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1569 : lean_farms.insns.getD 1569 .bad = .store 8 7 (.reg 4) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1570 : lean_farms.insns.getD 1570 .bad = .store 8 7 (.reg 1) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1571 : lean_farms.insns.getD 1571 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1572 : lean_farms.insns.getD 1572 .bad = .load 8 2 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1573 : lean_farms.insns.getD 1573 .bad = .load 8 3 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1574 : lean_farms.insns.getD 1574 .bad = .load 8 4 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1575 : lean_farms.insns.getD 1575 .bad = .store 8 7 (.reg 1) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1576 : lean_farms.insns.getD 1576 .bad = .store 8 7 (.reg 2) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1577 : lean_farms.insns.getD 1577 .bad = .store 8 7 (.reg 3) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1578 : lean_farms.insns.getD 1578 .bad = .store 8 7 (.reg 4) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1579 : lean_farms.insns.getD 1579 .bad = .store 8 7 (.reg 9) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1580 : lean_farms.insns.getD 1580 .bad = .load 8 5 10 0xfffffffffffffef0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1581 : lean_farms.insns.getD 1581 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1582 : lean_farms.insns.getD 1582 .bad = .load 8 5 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1583 : lean_farms.insns.getD 1583 .bad = .store 8 7 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1584 : lean_farms.insns.getD 1584 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1585 : lean_farms.insns.getD 1585 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1586 : lean_farms.insns.getD 1586 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1587 : lean_farms.insns.getD 1587 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1588 : lean_farms.insns.getD 1588 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1589 : lean_farms.insns.getD 1589 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1590 : lean_farms.insns.getD 1590 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1591 : lean_farms.insns.getD 1591 .bad = .store 8 10 (.reg 0) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1592 : lean_farms.insns.getD 1592 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1593 : lean_farms.insns.getD 1593 .bad = .store 8 10 (.reg 0) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1594 : lean_farms.insns.getD 1594 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1595 : lean_farms.insns.getD 1595 .bad = .store 8 10 (.reg 0) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1596 : lean_farms.insns.getD 1596 .bad = .store 8 10 (.reg 8) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1597 : lean_farms.insns.getD 1597 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1598 : lean_farms.insns.getD 1598 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1599 : lean_farms.insns.getD 1599 .bad = .load 8 4 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1600 : lean_farms.insns.getD 1600 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1601 : lean_farms.insns.getD 1601 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1602 : lean_farms.insns.getD 1602 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1603 : lean_farms.insns.getD 1603 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1604 : lean_farms.insns.getD 1604 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1605 : lean_farms.insns.getD 1605 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1606 : lean_farms.insns.getD 1606 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1607 : lean_farms.insns.getD 1607 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1608 : lean_farms.insns.getD 1608 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1609 : lean_farms.insns.getD 1609 .bad = .load 8 4 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1610 : lean_farms.insns.getD 1610 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1611 : lean_farms.insns.getD 1611 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1612 : lean_farms.insns.getD 1612 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1613 : lean_farms.insns.getD 1613 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1614 : lean_farms.insns.getD 1614 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1615 : lean_farms.insns.getD 1615 .bad = .load 8 0 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1616 : lean_farms.insns.getD 1616 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1617 : lean_farms.insns.getD 1617 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1618 : lean_farms.insns.getD 1618 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1619 : lean_farms.insns.getD 1619 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1620 : lean_farms.insns.getD 1620 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1621 : lean_farms.insns.getD 1621 .bad = .load 8 5 10 0xfffffffffffffee8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1622 : lean_farms.insns.getD 1622 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1623 : lean_farms.insns.getD 1623 .bad = .load 8 5 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1624 : lean_farms.insns.getD 1624 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1625 : lean_farms.insns.getD 1625 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1626 : lean_farms.insns.getD 1626 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1627 : lean_farms.insns.getD 1627 .bad = .store 8 6 (.reg 2) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1628 : lean_farms.insns.getD 1628 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1629 : lean_farms.insns.getD 1629 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1630 : lean_farms.insns.getD 1630 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1631 : lean_farms.insns.getD 1631 .bad = .load 8 2 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1632 : lean_farms.insns.getD 1632 .bad = .load 8 3 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1633 : lean_farms.insns.getD 1633 .bad = .load 8 4 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1634 : lean_farms.insns.getD 1634 .bad = .load 8 1 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1635 : lean_farms.insns.getD 1635 .bad = .store 8 7 (.reg 2) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1636 : lean_farms.insns.getD 1636 .bad = .store 8 7 (.reg 3) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1637 : lean_farms.insns.getD 1637 .bad = .store 8 7 (.reg 4) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1638 : lean_farms.insns.getD 1638 .bad = .store 8 7 (.reg 1) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1639 : lean_farms.insns.getD 1639 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1640 : lean_farms.insns.getD 1640 .bad = .load 8 2 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1641 : lean_farms.insns.getD 1641 .bad = .load 8 3 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1642 : lean_farms.insns.getD 1642 .bad = .load 8 4 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1643 : lean_farms.insns.getD 1643 .bad = .store 8 7 (.reg 1) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1644 : lean_farms.insns.getD 1644 .bad = .store 8 7 (.reg 2) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1645 : lean_farms.insns.getD 1645 .bad = .store 8 7 (.reg 3) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1646 : lean_farms.insns.getD 1646 .bad = .store 8 7 (.reg 4) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1647 : lean_farms.insns.getD 1647 .bad = .store 8 7 (.reg 9) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1648 : lean_farms.insns.getD 1648 .bad = .load 8 5 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1649 : lean_farms.insns.getD 1649 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1650 : lean_farms.insns.getD 1650 .bad = .load 8 5 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1651 : lean_farms.insns.getD 1651 .bad = .store 8 7 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1652 : lean_farms.insns.getD 1652 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1653 : lean_farms.insns.getD 1653 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1654 : lean_farms.insns.getD 1654 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1655 : lean_farms.insns.getD 1655 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1656 : lean_farms.insns.getD 1656 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1657 : lean_farms.insns.getD 1657 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1658 : lean_farms.insns.getD 1658 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1659 : lean_farms.insns.getD 1659 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1660 : lean_farms.insns.getD 1660 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1661 : lean_farms.insns.getD 1661 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1662 : lean_farms.insns.getD 1662 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1663 : lean_farms.insns.getD 1663 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1664 : lean_farms.insns.getD 1664 .bad = .store 8 10 (.reg 8) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1665 : lean_farms.insns.getD 1665 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1666 : lean_farms.insns.getD 1666 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1667 : lean_farms.insns.getD 1667 .bad = .load 8 4 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1668 : lean_farms.insns.getD 1668 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1669 : lean_farms.insns.getD 1669 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1670 : lean_farms.insns.getD 1670 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1671 : lean_farms.insns.getD 1671 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1672 : lean_farms.insns.getD 1672 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffc8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1673 : lean_farms.insns.getD 1673 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1674 : lean_farms.insns.getD 1674 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1675 : lean_farms.insns.getD 1675 .bad = .alu true 0xb0 2 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1676 : lean_farms.insns.getD 1676 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1677 : lean_farms.insns.getD 1677 .bad = .load 8 4 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1678 : lean_farms.insns.getD 1678 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1679 : lean_farms.insns.getD 1679 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1680 : lean_farms.insns.getD 1680 .bad = .call 656 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1681 : lean_farms.insns.getD 1681 .bad = .jmp true 0x50 0 (.imm 0x0) 1748 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1682 : lean_farms.insns.getD 1682 .bad = .load 8 1 10 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1683 : lean_farms.insns.getD 1683 .bad = .load 8 2 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1684 : lean_farms.insns.getD 1684 .bad = .alu true 0x0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1685 : lean_farms.insns.getD 1685 .bad = .load 8 0 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1686 : lean_farms.insns.getD 1686 .bad = .jmp true 0x20 0 (.reg 2) 1736 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1687 : lean_farms.insns.getD 1687 .bad = .load 8 5 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1688 : lean_farms.insns.getD 1688 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1689 : lean_farms.insns.getD 1689 .bad = .load 8 5 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1690 : lean_farms.insns.getD 1690 .bad = .store 8 6 (.reg 5) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1691 : lean_farms.insns.getD 1691 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1692 : lean_farms.insns.getD 1692 .bad = .store 8 6 (.reg 5) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1693 : lean_farms.insns.getD 1693 .bad = .store 8 6 (.reg 2) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1694 : lean_farms.insns.getD 1694 .bad = .lddw 5 0x313030534f50464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1695 : lean_farms.insns.getD 1695 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1696 : lean_farms.insns.getD 1696 .bad = .store 8 7 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1697 : lean_farms.insns.getD 1697 .bad = .load 8 2 6 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1698 : lean_farms.insns.getD 1698 .bad = .load 8 3 6 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1699 : lean_farms.insns.getD 1699 .bad = .load 8 4 6 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1700 : lean_farms.insns.getD 1700 .bad = .load 8 6 6 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1701 : lean_farms.insns.getD 1701 .bad = .store 8 7 (.reg 2) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1702 : lean_farms.insns.getD 1702 .bad = .store 8 7 (.reg 3) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1703 : lean_farms.insns.getD 1703 .bad = .store 8 7 (.reg 4) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1704 : lean_farms.insns.getD 1704 .bad = .store 8 7 (.reg 6) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1705 : lean_farms.insns.getD 1705 .bad = .load 8 2 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1706 : lean_farms.insns.getD 1706 .bad = .load 8 3 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1707 : lean_farms.insns.getD 1707 .bad = .load 8 4 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1708 : lean_farms.insns.getD 1708 .bad = .load 8 6 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1709 : lean_farms.insns.getD 1709 .bad = .store 8 7 (.reg 2) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1710 : lean_farms.insns.getD 1710 .bad = .store 8 7 (.reg 3) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1711 : lean_farms.insns.getD 1711 .bad = .store 8 7 (.reg 4) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1712 : lean_farms.insns.getD 1712 .bad = .store 8 7 (.reg 6) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1713 : lean_farms.insns.getD 1713 .bad = .store 8 7 (.reg 9) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1714 : lean_farms.insns.getD 1714 .bad = .load 8 5 10 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1715 : lean_farms.insns.getD 1715 .bad = .store 8 7 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1716 : lean_farms.insns.getD 1716 .bad = .store 8 7 (.reg 1) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1717 : lean_farms.insns.getD 1717 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1718 : lean_farms.insns.getD 1718 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1719 : lean_farms.insns.getD 1719 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1720 : lean_farms.insns.getD 1720 .bad = .jmp true 0x50 1 (.imm 0x0) 1747 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1721 : lean_farms.insns.getD 1721 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1722 : lean_farms.insns.getD 1722 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1723 : lean_farms.insns.getD 1723 .bad = .load 8 0 10 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1724 : lean_farms.insns.getD 1724 .bad = .store 8 10 (.reg 0) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1725 : lean_farms.insns.getD 1725 .bad = .load 8 0 10 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1726 : lean_farms.insns.getD 1726 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1727 : lean_farms.insns.getD 1727 .bad = .load 8 0 10 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1728 : lean_farms.insns.getD 1728 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1729 : lean_farms.insns.getD 1729 .bad = .store 8 10 (.reg 8) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1730 : lean_farms.insns.getD 1730 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1731 : lean_farms.insns.getD 1731 .bad = .alu true 0xb0 3 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1732 : lean_farms.insns.getD 1732 .bad = .load 8 4 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1733 : lean_farms.insns.getD 1733 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1734 : lean_farms.insns.getD 1734 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1735 : lean_farms.insns.getD 1735 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1736 : lean_farms.insns.getD 1736 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1737 : lean_farms.insns.getD 1737 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1738 : lean_farms.insns.getD 1738 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1739 : lean_farms.insns.getD 1739 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1740 : lean_farms.insns.getD 1740 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1741 : lean_farms.insns.getD 1741 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1742 : lean_farms.insns.getD 1742 .bad = .lddw 0 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1743 : lean_farms.insns.getD 1743 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1744 : lean_farms.insns.getD 1744 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1745 : lean_farms.insns.getD 1745 .bad = .alu true 0xb0 0 (.imm 0x1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1746 : lean_farms.insns.getD 1746 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1747 : lean_farms.insns.getD 1747 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1748 : lean_farms.insns.getD 1748 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1749 : lean_farms.insns.getD 1749 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1750 : lean_farms.insns.getD 1750 .bad = .alu true 0xb0 7 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1751 : lean_farms.insns.getD 1751 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1752 : lean_farms.insns.getD 1752 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1753 : lean_farms.insns.getD 1753 .bad = .alu true 0xb0 2 (.reg 3) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1754 : lean_farms.insns.getD 1754 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1755 : lean_farms.insns.getD 1755 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1756 : lean_farms.insns.getD 1756 .bad = .jmp true 0x50 1 (.imm 0x0) 1759 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1757 : lean_farms.insns.getD 1757 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1758 : lean_farms.insns.getD 1758 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1759 : lean_farms.insns.getD 1759 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1760 : lean_farms.insns.getD 1760 .bad = .jmp true 0x10 1 (.imm 0xa5) 1763 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1761 : lean_farms.insns.getD 1761 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1762 : lean_farms.insns.getD 1762 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1763 : lean_farms.insns.getD 1763 .bad = .alu true 0xb0 2 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1764 : lean_farms.insns.getD 1764 .bad = .alu true 0x0 2 (.imm 0x78) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1765 : lean_farms.insns.getD 1765 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1766 : lean_farms.insns.getD 1766 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1767 : lean_farms.insns.getD 1767 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1768 : lean_farms.insns.getD 1768 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1769 : lean_farms.insns.getD 1769 .bad = .jmp true 0x50 1 (.imm 0x0) 1772 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1770 : lean_farms.insns.getD 1770 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1771 : lean_farms.insns.getD 1771 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1772 : lean_farms.insns.getD 1772 .bad = .load 4 1 6 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1773 : lean_farms.insns.getD 1773 .bad = .jmp true 0x10 1 (.imm 0x0) 1776 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1774 : lean_farms.insns.getD 1774 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1775 : lean_farms.insns.getD 1775 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1776 : lean_farms.insns.getD 1776 .bad = .load 1 1 6 0xc4 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1777 : lean_farms.insns.getD 1777 .bad = .jmp true 0x10 1 (.imm 0x1) 1780 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1778 : lean_farms.insns.getD 1778 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1779 : lean_farms.insns.getD 1779 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1780 : lean_farms.insns.getD 1780 .bad = .load 4 1 6 0xc5 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1781 : lean_farms.insns.getD 1781 .bad = .jmp true 0x10 1 (.imm 0x0) 1784 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1782 : lean_farms.insns.getD 1782 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1783 : lean_farms.insns.getD 1783 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1784 : lean_farms.insns.getD 1784 .bad = .load 4 1 6 0xd9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1785 : lean_farms.insns.getD 1785 .bad = .jmp true 0x10 1 (.imm 0x0) 1788 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1786 : lean_farms.insns.getD 1786 .bad = .alu true 0xb0 1 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1787 : lean_farms.insns.getD 1787 .bad = .ja 1790 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1788 : lean_farms.insns.getD 1788 .bad = .alu true 0xb0 0 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1789 : lean_farms.insns.getD 1789 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1790 : lean_farms.insns.getD 1790 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1791 : lean_farms.insns.getD 1791 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1792 : lean_farms.insns.getD 1792 .bad = .alu true 0xb0 6 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1793 : lean_farms.insns.getD 1793 .bad = .store 8 10 (.reg 2) 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1794 : lean_farms.insns.getD 1794 .bad = .store 8 10 (.reg 3) 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1795 : lean_farms.insns.getD 1795 .bad = .alu true 0xb0 9 (.reg 4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1796 : lean_farms.insns.getD 1796 .bad = .alu true 0xb0 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1797 : lean_farms.insns.getD 1797 .bad = .load 8 0 1 0x0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1798 : lean_farms.insns.getD 1798 .bad = .store 8 10 (.reg 0) 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1799 : lean_farms.insns.getD 1799 .bad = .load 8 0 1 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1800 : lean_farms.insns.getD 1800 .bad = .store 8 10 (.reg 0) 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1801 : lean_farms.insns.getD 1801 .bad = .load 8 7 1 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1802 : lean_farms.insns.getD 1802 .bad = .load 8 8 1 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1803 : lean_farms.insns.getD 1803 .bad = .load 8 2 1 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1804 : lean_farms.insns.getD 1804 .bad = .load 8 0 1 0x28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1805 : lean_farms.insns.getD 1805 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1806 : lean_farms.insns.getD 1806 .bad = .load 1 1 6 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1807 : lean_farms.insns.getD 1807 .bad = .jmp true 0x50 1 (.imm 0x0) 1811 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1808 : lean_farms.insns.getD 1808 .bad = .lddw 1 0x800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1809 : lean_farms.insns.getD 1809 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1810 : lean_farms.insns.getD 1810 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1811 : lean_farms.insns.getD 1811 .bad = .load 1 1 6 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1812 : lean_farms.insns.getD 1812 .bad = .jmp true 0x50 1 (.imm 0x0) 1816 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1813 : lean_farms.insns.getD 1813 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1814 : lean_farms.insns.getD 1814 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1815 : lean_farms.insns.getD 1815 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1816 : lean_farms.insns.getD 1816 .bad = .alu true 0xb0 1 (.reg 6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1817 : lean_farms.insns.getD 1817 .bad = .alu true 0x0 1 (.imm 0x28) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1818 : lean_farms.insns.getD 1818 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1819 : lean_farms.insns.getD 1819 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1820 : lean_farms.insns.getD 1820 .bad = .jmp true 0x10 1 (.imm 0x0) 2024 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1821 : lean_farms.insns.getD 1821 .bad = .load 8 1 6 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1822 : lean_farms.insns.getD 1822 .bad = .jmp true 0x10 1 (.imm 0x98) 1826 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1823 : lean_farms.insns.getD 1823 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1824 : lean_farms.insns.getD 1824 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1825 : lean_farms.insns.getD 1825 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1826 : lean_farms.insns.getD 1826 .bad = .load 8 1 6 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1827 : lean_farms.insns.getD 1827 .bad = .jmp true 0x50 1 (.imm 0x0) 2021 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1828 : lean_farms.insns.getD 1828 .bad = .load 8 1 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1829 : lean_farms.insns.getD 1829 .bad = .load 1 1 1 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1830 : lean_farms.insns.getD 1830 .bad = .jmp true 0x50 1 (.imm 0x0) 1834 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1831 : lean_farms.insns.getD 1831 .bad = .lddw 1 0x800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1832 : lean_farms.insns.getD 1832 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1833 : lean_farms.insns.getD 1833 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1834 : lean_farms.insns.getD 1834 .bad = .load 8 1 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1835 : lean_farms.insns.getD 1835 .bad = .load 8 1 1 0x50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1836 : lean_farms.insns.getD 1836 .bad = .jmp true 0x10 1 (.imm 0xa5) 1840 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1837 : lean_farms.insns.getD 1837 .bad = .lddw 1 0x400000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1838 : lean_farms.insns.getD 1838 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1839 : lean_farms.insns.getD 1839 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1840 : lean_farms.insns.getD 1840 .bad = .load 8 1 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1841 : lean_farms.insns.getD 1841 .bad = .load 1 1 1 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1842 : lean_farms.insns.getD 1842 .bad = .jmp true 0x50 1 (.imm 0x0) 2019 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1843 : lean_farms.insns.getD 1843 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1844 : lean_farms.insns.getD 1844 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1845 : lean_farms.insns.getD 1845 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1846 : lean_farms.insns.getD 1846 .bad = .jmp true 0x50 1 (.imm 0x0) 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1847 : lean_farms.insns.getD 1847 .bad = .alu true 0xb0 0 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1848 : lean_farms.insns.getD 1848 .bad = .alu true 0x0 0 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1849 : lean_farms.insns.getD 1849 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1850 : lean_farms.insns.getD 1850 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1851 : lean_farms.insns.getD 1851 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1852 : lean_farms.insns.getD 1852 .bad = .load 8 3 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1853 : lean_farms.insns.getD 1853 .bad = .call 1749 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1854 : lean_farms.insns.getD 1854 .bad = .jmp true 0x50 0 (.imm 0x0) 2028 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1855 : lean_farms.insns.getD 1855 .bad = .alu true 0xb0 1 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1856 : lean_farms.insns.getD 1856 .bad = .load 8 2 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1857 : lean_farms.insns.getD 1857 .bad = .load 8 3 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1858 : lean_farms.insns.getD 1858 .bad = .call 1749 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1859 : lean_farms.insns.getD 1859 .bad = .jmp true 0x50 0 (.imm 0x0) 2028 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1860 : lean_farms.insns.getD 1860 .bad = .alu true 0xb0 1 (.reg 8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1861 : lean_farms.insns.getD 1861 .bad = .alu true 0x0 1 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1862 : lean_farms.insns.getD 1862 .bad = .alu true 0xb0 2 (.reg 9) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1863 : lean_farms.insns.getD 1863 .bad = .alu true 0x0 2 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1864 : lean_farms.insns.getD 1864 .bad = .call 209 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1865 : lean_farms.insns.getD 1865 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1866 : lean_farms.insns.getD 1866 .bad = .jmp true 0x50 1 (.imm 0x0) 2017 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1867 : lean_farms.insns.getD 1867 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1868 : lean_farms.insns.getD 1868 .bad = .load 1 0 0 0x1 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1869 : lean_farms.insns.getD 1869 .bad = .store 8 10 (.reg 0) 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1870 : lean_farms.insns.getD 1870 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1871 : lean_farms.insns.getD 1871 .bad = .load 8 0 0 0x2 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1872 : lean_farms.insns.getD 1872 .bad = .store 8 10 (.reg 0) 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1873 : lean_farms.insns.getD 1873 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1874 : lean_farms.insns.getD 1874 .bad = .load 8 0 0 0xa := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1875 : lean_farms.insns.getD 1875 .bad = .store 8 10 (.reg 0) 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1876 : lean_farms.insns.getD 1876 .bad = .load 8 0 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1877 : lean_farms.insns.getD 1877 .bad = .load 8 0 0 0x12 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1878 : lean_farms.insns.getD 1878 .bad = .store 8 10 (.reg 0) 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1879 : lean_farms.insns.getD 1879 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1880 : lean_farms.insns.getD 1880 .bad = .load 1 0 0 0x84 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1881 : lean_farms.insns.getD 1881 .bad = .store 8 10 (.reg 0) 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1882 : lean_farms.insns.getD 1882 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1883 : lean_farms.insns.getD 1883 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffd8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1884 : lean_farms.insns.getD 1884 .bad = .syscall 0xd56b5fe9 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1885 : lean_farms.insns.getD 1885 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1886 : lean_farms.insns.getD 1886 .bad = .load 8 1 10 0xffffffffffffffd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1887 : lean_farms.insns.getD 1887 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1888 : lean_farms.insns.getD 1888 .bad = .jmp true 0x20 1 (.reg 5) 2015 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1889 : lean_farms.insns.getD 1889 .bad = .load 8 0 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1890 : lean_farms.insns.getD 1890 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1891 : lean_farms.insns.getD 1891 .bad = .jmp true 0x30 0 (.reg 5) 2015 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1892 : lean_farms.insns.getD 1892 .bad = .load 8 0 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1893 : lean_farms.insns.getD 1893 .bad = .jmp true 0x10 0 (.imm 0x0) 1911 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1894 : lean_farms.insns.getD 1894 .bad = .load 8 1 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1895 : lean_farms.insns.getD 1895 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1896 : lean_farms.insns.getD 1896 .bad = .alu true 0x10 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1897 : lean_farms.insns.getD 1897 .bad = .load 8 2 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1898 : lean_farms.insns.getD 1898 .bad = .alu true 0x20 2 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1899 : lean_farms.insns.getD 1899 .bad = .jmp true 0x10 0 (.imm 0x0) 1904 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1900 : lean_farms.insns.getD 1900 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1901 : lean_farms.insns.getD 1901 .bad = .alu true 0xb0 3 (.reg 2) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1902 : lean_farms.insns.getD 1902 .bad = .alu true 0x30 3 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1903 : lean_farms.insns.getD 1903 .bad = .ja 1905 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1904 : lean_farms.insns.getD 1904 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1905 : lean_farms.insns.getD 1905 .bad = .jmp true 0x50 3 (.reg 1) 1908 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1906 : lean_farms.insns.getD 1906 .bad = .store 8 10 (.reg 2) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1907 : lean_farms.insns.getD 1907 .bad = .ja 1912 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1908 : lean_farms.insns.getD 1908 .bad = .lddw 0 0x1800000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1909 : lean_farms.insns.getD 1909 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1910 : lean_farms.insns.getD 1910 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1911 : lean_farms.insns.getD 1911 .bad = .store 8 10 (.imm 0x0) 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1912 : lean_farms.insns.getD 1912 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1913 : lean_farms.insns.getD 1913 .bad = .jmp true 0x50 0 (.imm 0x0) 1916 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1914 : lean_farms.insns.getD 1914 .bad = .alu true 0xb0 1 (.imm 0x4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1915 : lean_farms.insns.getD 1915 .bad = .ja 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1916 : lean_farms.insns.getD 1916 .bad = .lddw 5 0x3130304d5241464c := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1917 : lean_farms.insns.getD 1917 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1918 : lean_farms.insns.getD 1918 .bad = .store 8 6 (.reg 5) 0x58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1919 : lean_farms.insns.getD 1919 .bad = .load 8 5 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1920 : lean_farms.insns.getD 1920 .bad = .store 8 6 (.reg 5) 0x60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1921 : lean_farms.insns.getD 1921 .bad = .load 8 1 8 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1922 : lean_farms.insns.getD 1922 .bad = .load 8 2 8 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1923 : lean_farms.insns.getD 1923 .bad = .load 8 3 8 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1924 : lean_farms.insns.getD 1924 .bad = .load 8 4 8 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1925 : lean_farms.insns.getD 1925 .bad = .store 8 6 (.reg 1) 0x68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1926 : lean_farms.insns.getD 1926 .bad = .store 8 6 (.reg 2) 0x70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1927 : lean_farms.insns.getD 1927 .bad = .store 8 6 (.reg 3) 0x78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1928 : lean_farms.insns.getD 1928 .bad = .store 8 6 (.reg 4) 0x80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1929 : lean_farms.insns.getD 1929 .bad = .load 8 1 9 0x8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1930 : lean_farms.insns.getD 1930 .bad = .load 8 2 9 0x10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1931 : lean_farms.insns.getD 1931 .bad = .load 8 3 9 0x18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1932 : lean_farms.insns.getD 1932 .bad = .load 8 4 9 0x20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1933 : lean_farms.insns.getD 1933 .bad = .store 8 6 (.reg 1) 0x88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1934 : lean_farms.insns.getD 1934 .bad = .store 8 6 (.reg 2) 0x90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1935 : lean_farms.insns.getD 1935 .bad = .store 8 6 (.reg 3) 0x98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1936 : lean_farms.insns.getD 1936 .bad = .store 8 6 (.reg 4) 0xa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1937 : lean_farms.insns.getD 1937 .bad = .load 8 5 10 0xffffffffffffff18 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1938 : lean_farms.insns.getD 1938 .bad = .store 8 6 (.reg 5) 0xa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1939 : lean_farms.insns.getD 1939 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1940 : lean_farms.insns.getD 1940 .bad = .store 8 6 (.reg 5) 0xb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1941 : lean_farms.insns.getD 1941 .bad = .load 8 5 10 0xffffffffffffff28 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1942 : lean_farms.insns.getD 1942 .bad = .store 8 6 (.reg 5) 0xb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1943 : lean_farms.insns.getD 1943 .bad = .load 8 0 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1944 : lean_farms.insns.getD 1944 .bad = .jmp true 0x10 0 (.imm 0x0) 1949 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1945 : lean_farms.insns.getD 1945 .bad = .alu true 0xb0 1 (.imm 0xffffffffffffffff) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1946 : lean_farms.insns.getD 1946 .bad = .load 8 5 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1947 : lean_farms.insns.getD 1947 .bad = .alu true 0x30 1 (.reg 5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1948 : lean_farms.insns.getD 1948 .bad = .ja 1950 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1949 : lean_farms.insns.getD 1949 .bad = .alu true 0xb0 1 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1950 : lean_farms.insns.getD 1950 .bad = .store 8 6 (.reg 1) 0xc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1951 : lean_farms.insns.getD 1951 .bad = .load 8 5 10 0xffffffffffffff10 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1952 : lean_farms.insns.getD 1952 .bad = .store 8 6 (.reg 5) 0xc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1953 : lean_farms.insns.getD 1953 .bad = .store 8 6 (.imm 0x0) 0xd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1954 : lean_farms.insns.getD 1954 .bad = .store 8 6 (.imm 0x0) 0xd8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1955 : lean_farms.insns.getD 1955 .bad = .store 8 6 (.imm 0x0) 0xe0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1956 : lean_farms.insns.getD 1956 .bad = .store 8 6 (.imm 0x0) 0xe8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1957 : lean_farms.insns.getD 1957 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1958 : lean_farms.insns.getD 1958 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1959 : lean_farms.insns.getD 1959 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1960 : lean_farms.insns.getD 1960 .bad = .jmp true 0x50 1 (.imm 0x0) 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1961 : lean_farms.insns.getD 1961 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1962 : lean_farms.insns.getD 1962 .bad = .alu true 0x0 2 (.imm 0xffffffffffffffb8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1963 : lean_farms.insns.getD 1963 .bad = .load 8 0 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1964 : lean_farms.insns.getD 1964 .bad = .store 8 10 (.reg 0) 0xffffffffffffffb8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1965 : lean_farms.insns.getD 1965 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1966 : lean_farms.insns.getD 1966 .bad = .store 8 10 (.reg 0) 0xffffffffffffffc0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1967 : lean_farms.insns.getD 1967 .bad = .store 8 10 (.reg 9) 0xffffffffffffffc8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1968 : lean_farms.insns.getD 1968 .bad = .load 8 0 10 0xffffffffffffff48 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1969 : lean_farms.insns.getD 1969 .bad = .store 8 10 (.reg 0) 0xffffffffffffffd0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1970 : lean_farms.insns.getD 1970 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1971 : lean_farms.insns.getD 1971 .bad = .load 8 3 10 0xffffffffffffff00 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1972 : lean_farms.insns.getD 1972 .bad = .load 8 4 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1973 : lean_farms.insns.getD 1973 .bad = .alu true 0xb0 5 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1974 : lean_farms.insns.getD 1974 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1975 : lean_farms.insns.getD 1975 .bad = .jmp true 0x50 0 (.imm 0x0) 2028 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1976 : lean_farms.insns.getD 1976 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1977 : lean_farms.insns.getD 1977 .bad = .call 321 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1978 : lean_farms.insns.getD 1978 .bad = .alu true 0xb0 1 (.reg 0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1979 : lean_farms.insns.getD 1979 .bad = .jmp true 0x50 1 (.imm 0x0) 2027 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1980 : lean_farms.insns.getD 1980 .bad = .alu true 0xb0 2 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1981 : lean_farms.insns.getD 1981 .bad = .alu true 0x0 2 (.imm 0xffffffffffffff50) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1982 : lean_farms.insns.getD 1982 .bad = .store 8 10 (.reg 9) 0xffffffffffffff50 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1983 : lean_farms.insns.getD 1983 .bad = .load 8 0 10 0xffffffffffffff38 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1984 : lean_farms.insns.getD 1984 .bad = .store 8 10 (.reg 0) 0xffffffffffffff58 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1985 : lean_farms.insns.getD 1985 .bad = .load 8 0 10 0xffffffffffffff40 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1986 : lean_farms.insns.getD 1986 .bad = .store 8 10 (.reg 0) 0xffffffffffffff60 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1987 : lean_farms.insns.getD 1987 .bad = .load 8 0 10 0xffffffffffffff30 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1988 : lean_farms.insns.getD 1988 .bad = .store 8 10 (.reg 0) 0xffffffffffffff68 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1989 : lean_farms.insns.getD 1989 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1990 : lean_farms.insns.getD 1990 .bad = .alu true 0x0 1 (.imm 0xffffffffffffff70) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1991 : lean_farms.insns.getD 1991 .bad = .store 4 10 (.imm 0x6d726166) 0xffffffffffffff70 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1992 : lean_farms.insns.getD 1992 .bad = .alu true 0xb0 3 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1993 : lean_farms.insns.getD 1993 .bad = .alu true 0x0 3 (.imm 0xffffffffffffff74) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1994 : lean_farms.insns.getD 1994 .bad = .load 8 0 10 0xffffffffffffff20 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1995 : lean_farms.insns.getD 1995 .bad = .store 1 10 (.reg 0) 0xffffffffffffff74 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1996 : lean_farms.insns.getD 1996 .bad = .alu true 0xb0 4 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1997 : lean_farms.insns.getD 1997 .bad = .alu true 0x0 4 (.imm 0xffffffffffffff78) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1998 : lean_farms.insns.getD 1998 .bad = .store 8 10 (.reg 1) 0xffffffffffffff78 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_1999 : lean_farms.insns.getD 1999 .bad = .store 8 10 (.imm 0x4) 0xffffffffffffff80 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2000 : lean_farms.insns.getD 2000 .bad = .alu true 0x0 6 (.imm 0x8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2001 : lean_farms.insns.getD 2001 .bad = .store 8 10 (.reg 6) 0xffffffffffffff88 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2002 : lean_farms.insns.getD 2002 .bad = .store 8 10 (.imm 0x20) 0xffffffffffffff90 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2003 : lean_farms.insns.getD 2003 .bad = .store 8 10 (.reg 3) 0xffffffffffffff98 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2004 : lean_farms.insns.getD 2004 .bad = .store 8 10 (.imm 0x1) 0xffffffffffffffa0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2005 : lean_farms.insns.getD 2005 .bad = .alu true 0xb0 1 (.reg 10) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2006 : lean_farms.insns.getD 2006 .bad = .alu true 0x0 1 (.imm 0xffffffffffffffa8) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2007 : lean_farms.insns.getD 2007 .bad = .store 8 10 (.reg 4) 0xffffffffffffffa8 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2008 : lean_farms.insns.getD 2008 .bad = .store 8 10 (.imm 0x3) 0xffffffffffffffb0 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2009 : lean_farms.insns.getD 2009 .bad = .alu true 0xb0 3 (.imm 0x0) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2010 : lean_farms.insns.getD 2010 .bad = .load 8 4 10 0xffffffffffffff08 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2011 : lean_farms.insns.getD 2011 .bad = .alu true 0xb0 5 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2012 : lean_farms.insns.getD 2012 .bad = .alu true 0xb0 1 (.reg 7) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2013 : lean_farms.insns.getD 2013 .bad = .call 364 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2014 : lean_farms.insns.getD 2014 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2015 : lean_farms.insns.getD 2015 .bad = .alu true 0xb0 0 (.imm 0x4) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2016 : lean_farms.insns.getD 2016 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2017 : lean_farms.insns.getD 2017 .bad = .alu true 0xb0 0 (.imm 0x5) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2018 : lean_farms.insns.getD 2018 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2019 : lean_farms.insns.getD 2019 .bad = .alu true 0xb0 0 (.imm 0x6) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2020 : lean_farms.insns.getD 2020 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2021 : lean_farms.insns.getD 2021 .bad = .lddw 0 0x900000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2022 : lean_farms.insns.getD 2022 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2023 : lean_farms.insns.getD 2023 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2024 : lean_farms.insns.getD 2024 .bad = .lddw 0 0x1200000000 := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2025 : lean_farms.insns.getD 2025 .bad = .bad := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2026 : lean_farms.insns.getD 2026 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2027 : lean_farms.insns.getD 2027 .bad = .alu true 0xb0 0 (.reg 1) := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel
@[simp high] theorem lean_farms_2028 : lean_farms.insns.getD 2028 .bad = .exit := by
  rw [insns_getD _ (by rw [lean_farms_size]; decide)]; decide +kernel

end Spec.Built
