import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-!
# Internal three-term progression-free subsets of 62 published supports

For N from 81 through 142, S is the four-term extremal representative in
Cariboni's OEIS A003003 attachment. W is an explicit three-term-free subset.
Each declaration checks containment, both sizes and both progression constraints.
These declarations establish lower bounds for the internal maximum. The companion
table reports the SAT upper bounds for these specific representatives.
In each hexadecimal mask, bit x corresponds to the positive integer x.

https://oeis.org/A003003/a003003_1.txt
-/

open OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

namespace InternalThree

/-- A bit represents one of the integer positions 1 through N. -/
def points (N mask : ℕ) := (Finset.Icc 1 N).filter (fun x => mask.testBit x)

def overlap (mask d : ℕ) := mask &&& (mask >>> d) &&& (mask >>> (2*d))

/-- A common bit in the three shifted masks is exactly the obstruction for its difference. -/
theorem triple_free {N mask : ℕ}
    (checks : ∀ d ∈ Finset.Icc 1 (N/2), overlap mask d = 0) :
    ((points N mask : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) := by
  apply free_of_noAP (by decide : 1 < 3)
  rintro ⟨a,d,hd,hm⟩
  have h0 : a ∈ points N mask := by simpa using hm 0 (by decide)
  have h1 : a+d ∈ points N mask := by simpa using hm 1 (by decide)
  have h2 : a+2*d ∈ points N mask := hm 2 (by decide)
  have a0 := (Finset.mem_filter.mp h0).2
  have a1 := (Finset.mem_filter.mp h1).2
  have a2 := (Finset.mem_filter.mp h2).2
  have hN := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).2
  have hz := checks d (Finset.mem_Icc.mpr ⟨hd,by omega⟩)
  have hb : (overlap mask d).testBit a = false := by rw [hz, Nat.zero_testBit]
  have b1 : mask.testBit (d+a) = true := by simpa only [Nat.add_comm d a] using a1
  have b2 : mask.testBit (2*d+a) = true := by simpa only [Nat.add_comm (2*d) a] using a2
  simp [overlap,Nat.testBit_and,Nat.testBit_shiftRight,a0,b1,b2] at hb

end InternalThree

namespace InternalThree

def overlap_four (mask d : ℕ) := overlap mask d &&& (mask >>> (3*d))

theorem four_free {N mask : ℕ}
    (checks : ∀ d ∈ Finset.Icc 1 (N/3), overlap_four mask d = 0) :
    ((points N mask : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ) := by
  apply free_of_noAP (by decide : 1 < 4)
  rintro ⟨a,d,hd,hm⟩
  have mm (i : ℕ) (hi : i < 4) : mask.testBit (a+i*d) = true :=
    (Finset.mem_filter.mp (hm i hi)).2
  have b0 : mask.testBit a = true := by simpa using mm 0 (by decide)
  have b1 : mask.testBit (d+a) = true := by simpa [Nat.add_comm] using mm 1 (by decide)
  have b2 : mask.testBit (2*d+a) = true := by simpa [Nat.add_comm] using mm 2 (by decide)
  have b3 : mask.testBit (3*d+a) = true := by simpa [Nat.add_comm] using mm 3 (by decide)
  have hN := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hm 3 (by decide))).1).2
  have hz := checks d (Finset.mem_Icc.mpr ⟨hd,by omega⟩)
  have hb : (overlap_four mask d).testBit a = false := by rw [hz, Nat.zero_testBit]
  simp [overlap_four,overlap,Nat.testBit_and,Nat.testBit_shiftRight,b0,b1,b2,b3] at hb

def Verified (N S W cardS cardW : ℕ) : Prop :=
  points N W ⊆ points N S ∧ (points N W).card = cardW ∧ (points N S).card = cardS ∧
  ((points N W : Finset ℕ) : Set ℕ).IsAPOfLengthFree (3 : ℕ) ∧
  ((points N S : Finset ℕ) : Set ℕ).IsAPOfLengthFree (4 : ℕ)

theorem certify {N S W cardS cardW : ℕ}
    (hsub : points N W ⊆ points N S)
    (hw : (points N W).card = cardW) (hs : (points N S).card = cardS)
    (h3 : ∀ d ∈ Finset.Icc 1 (N/2), overlap W d = 0)
    (h4 : ∀ d ∈ Finset.Icc 1 (N/3), overlap_four S d = 0) :
    Verified N S W cardS cardW := ⟨hsub,hw,hs,triple_free h3,four_free h4⟩

end InternalThree

namespace InternalThree

theorem lower_81 : Verified 81 0x3b701ce80b71c010d876e 0x13200c6802400000d8066 37 19 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_82 : Verified 82 0x6e68ec1035a65206d436e 0xc48a0002122120450066 38 19 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_83 : Verified 83 0xe3b074c0549d9408e876e 0xa1b014c04008140848300 38 19 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_84 : Verified 84 0x16e68ec1035a65206d436e 0x10c08a4002122120450162 39 20 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_85 : Verified 85 0x38e876411b2b4804e3b46e 0x86836010900400482906c 39 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_86 : Verified 86 0x71b82b58158a30d037076e 0x50b00b1800000050330328 39 20 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_87 : Verified 87 0xd6a6ce009b874804e3b46e 0xd0068c0012000800c1a066 40 20 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_88 : Verified 88 0x1da3b1ca0038ed4814d076e 0x5a0b1000030200800d014c 40 19 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_89 : Verified 89 0x3639a3534047370228c876e 0x341800530040060228c006c 40 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_90 : Verified 90 0x768ed1d800568ec400b876e 0x360cc000004086c000b0660 40 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_91 : Verified 91 0xed1d8e0029d3a6010e3716e 0x810d8600090102000a3414a 41 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_92 : Verified 92 0x16e2d33460147370220d876e 0x1680c30060000250220d0162 41 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_93 : Verified 93 0x36e510b582d3162085c3716e 0x3605102502c0002080806046 42 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_94 : Verified 94 0x665a3b414894b8b202b7056e 0x26002200481418a200360144 42 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_95 : Verified 95 0xb716c2e1803a56e0045b076e 0xa406c04100200220045a0264 42 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_96 : Verified 96 0x1d85ce38002dc5ac6040b876e 0x118144000029442c60002806c 42 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_97 : Verified 97 0x39b0ed1a80641d38d040dc36e 0x31a0851800600028d0401430a 43 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_98 : Verified 98 0x76e0dc3001a1b702d3803876e 0x3600583001000600c30010066 43 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_99 : Verified 99 0xe71d0e8a0219b8114d48ec36e 0xa6100488000900114800cc148 44 21 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_100 : Verified 100 0x19da2b160145b8b6040b0d876e 0x105a091201410084000a098640 44 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_101 : Verified 101 0x3b46e2dc0016d1d8800b8b716e 0x1a0460c40010400880080a606c 45 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_102 : Verified 102 0x6d1d86ca48036e5125244b436e 0x6500868048004c012000434328 45 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_103 : Verified 103 0xed1d87400ad62e0020ec5b076e 0xcc0d800008800a0020045a0264 45 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_104 : Verified 104 0x1ad3a3890c518dc48005b8b716e 0x91a1000c51880000002833064 46 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_105 : Verified 105 0x3716e2dc000b716e0005b8b716e 0x161402c40002602c000018a0168 47 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_106 : Verified 106 0x5b8b716c0045b8b60022dc5b8b6 0x430a006c0041001600220c100b4 47 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_107 : Verified 107 0xb716e2dc000b716e0005b8b716e 0x16142294000a2022000008b4148 48 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_108 : Verified 108 0x16e2dc5b80016e2dc000b716e2dc 0x2c2845280014404400001168290 48 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_109 : Verified 109 0x2dc5b8b70000ed1da800762d436e 0xd858805000000182800642c002c 48 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_110 : Verified 110 0x6dc1b8b70000ed1da800762d436e 0x218108a500008c01a000142c0046 48 23 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_111 : Verified 111 0xdc5b8b70000ed1da80016e39076e 0x48410910000a504a000002290328 48 22 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_112 : Verified 112 0x19da2d85cc0145b0b98028b6171ce 0xca250508000110318008a610108 49 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_113 : Verified 113 0x2768b617300516c2e600a2d85c73a 0x328941420040440c200229840420 49 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_114 : Verified 114 0x5c73a1b4500674368a00ce86d16e6 0x583200245006240008000c06002c6 50 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_115 : Verified 115 0xb8e74368a00ce86d14019d0da2dcc 0xb0640048a00c48001000180c0058c 50 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_116 : Verified 116 0x167682e17300516c2e600a2d85c73a 0x163402601000100404600a2404c220 50 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_117 : Verified 117 0x368ed1da200240ed14a130748ec36e 0x328850d02000000100a1103408c148 50 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_118 : Verified 118 0x7361da37004053639b2000e90d876e 0x63411a30000042401220000009850c 50 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_119 : Verified 119 0x968dc709920238e17040276c0b876e 0x8681440012000081304021440b0228 50 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_120 : Verified 120 0x1968dc709920239a17040276c0dc36e 0x12800309900219014000042c080168 51 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_121 : Verified 121 0x3b701da3b0082162395811c680b876e 0x316011a0a0000000091811828010302 51 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_122 : Verified 122 0x768ed1da000068b46e1a100ed1d836e 0x468a40c200000000481a1002c198104 52 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_123 : Verified 123 0xedc0762c400a36c1da9000dc2e7056e 0xcc002420000202c0d01000402c60168 52 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_124 : Verified 124 0x1da83b47600017361da20009d837076e 0x18802346200014220402000848130308 52 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_125 : Verified 125 0x2dc5b83b500007451da2000db837076e 0x20c12822400005000522000098330504 52 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_126 : Verified 126 0x768ed1ca008073256d0400276c3b076e 0x1006408a00005225200000004c320066 53 24 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_127 : Verified 127 0xda346e289c04605c1b1a4046e28c876e 0xd8006c28000400581802400000848066 53 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_128 : Verified 128 0x1da3b5063b000816c0dcc1105ac0b876e 0x18a30502100000008008c110580090528 53 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_129 : Verified 129 0x2da346e289c04605c1b1a4046e28c876e 0x290342400040440100a12004602808448 54 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_130 : Verified 130 0x5ce83a52e210056c2e700010db837076e 0x18681202401000000c500010828310642 54 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_131 : Verified 131 0xedc1b86dc0000371676808118e909876e 0xc580186c0000001005080811829010044 54 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_132 : Verified 132 0x16e68ec173400106e5362800076c3b076e 0x2c684411200000025062800006c300100 55 25 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_133 : Verified 133 0x361b8b71640021704ada2a01274a0d876e 0x161b080000002110005a2800000a0d8144 55 26 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_134 : Verified 134 0x6d83516e68002386e2dc4800076c3b076e 0x458011682000028240d00000002c30022c 56 26 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_135 : Verified 135 0xe7435a39380048cc34e8802056e2dc076e 0xc3410a1000004848046080000422940522 56 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_136 : Verified 136 0x1b9c48e3a0c00d189d146c0811ca85b076e 0xb144061a08008000000200810ca01b0504 56 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_137 : Verified 137 0x3b61d83b7000023b072d4001167680e876e 0x32009819400000220504400116208088204 56 26 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_138 : Verified 138 0x73a0ec59d8000516e2dc58000368b71076e 0x3180680000000512808c58000000a310342 57 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_139 : Verified 139 0xec72e48ec500101c071da80182e3837076e 0x6032808c410010040001880182c00230046 57 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_140 : Verified 140 0x1cd8768dc4001004e2dc5b88022ce905876e 0x8c032814400000400844308002c09018602 57 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_141 : Verified 141 0x3b476a4ca4141103b434a8001c32992b716e 0x143600884141001a000800010300003306c 58 27 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

theorem lower_142 : Verified 142 0x768ed418ec580000b7076380010db837076e 0x3406c0086408000010016180010098320520 58 28 :=
  certify (by decide) (by decide) (by decide) (by decide) (by decide)

end InternalThree
